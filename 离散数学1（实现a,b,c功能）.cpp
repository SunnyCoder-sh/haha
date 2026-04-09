/*readme代码运行前一定认真读:输入时的写法替换：条件输入用->，
						   双条件输入用<->，
						   逻辑非输入用！
						   合取输入用：&，
						   析取输入用：|
本代码仅实现一个命题的情况，多个命题的关系和推理正确性的判断详见文件：离散数学2，3
*/
#include <stdio.h>   // 输入输出函数（printf、fgets等）
#include <string.h>  // 字符串处理（strcat、strcpy、memset等）
#include <ctype.h>   // 字符判断（isalpha判断字母、isspace判断空格）
#include <stdbool.h> // C语言布尔类型（true/false）

// 宏定义：常量设置，方便修改
#define MAX_VAR 26    // 最多支持26个命题变元（a-z）
#define MAX_EXPR 256  // 公式最大长度
#define MAX_ROW 1024  // 真值表最大行数

// 全局变量：存储命题变元数组 + 变元个数
char var_list[MAX_VAR];
int var_cnt = 0;

// ====================== 工具函数 ======================

// 运算符优先级函数
// 数字越大，优先级越高
int precedence(char op) {
	switch (op) {
		case '!': return 4; // 否定（最高）
		case '&': return 3; // 合取
		case '|': return 2; // 析取
		case '>': return 1; // 条件
		case '=': return 0; // 双条件（最低）
		default: return -1;
	}
}

// 二元逻辑运算：计算 a op b 的结果
bool calc(bool a, bool b, char op) {
	switch (op) {
		case '&': return a && b;  // 合取：同时为真才真
		case '|': return a || b;  // 析取：一个为真就真
		case '>': return !a || b;// 条件：p->q 等价于 非p∨q
		case '=': return a == b; // 双条件：同真同假
		default: return false;
	}
}

// 对命题变元按字母顺序排序（a→z顺序）
void sort_vars() {
	for (int i = 0; i < var_cnt - 1; i++) {
		for (int j = i + 1; j < var_cnt; j++) {
			if (var_list[i] > var_list[j]) {
				char t = var_list[i];
				var_list[i] = var_list[j];
				var_list[j] = t;
			}
		}
	}
}

// ====================== 核心：中缀转后缀（支持 -> 和 <->）======================
void infix2postfix(char *infix, char *postfix) {
	char stack[MAX_EXPR];
	int top = -1, j = 0;
	int len = strlen(infix);
	
	for (int i = 0; i < len; i++) {
		char c = infix[i];
		if (isspace(c)) continue;
		
		// 处理 ->
		if (c == '-' && i+1 < len && infix[i+1] == '>') {
			c = '>';
			i++;
		}
		// 处理 <->
		else if (c == '<' && i+1 < len && infix[i+1] == '-' && i+2 < len && infix[i+2] == '>') {
			c = '=';
			i += 2;
		}
		
		if (isalpha(c)) {
			postfix[j++] = c;
			bool found = false;
			for (int k = 0; k < var_cnt; k++)
				if (var_list[k] == c) { found = true; break; }
			if (!found) var_list[var_cnt++] = c;
		} else if (c == '(') {
			stack[++top] = c;
		} else if (c == ')') {
			while (top != -1 && stack[top] != '(')
				postfix[j++] = stack[top--];
			top--;
		} else {
			while (top != -1 && stack[top] != '(' && precedence(stack[top]) >= precedence(c))
				postfix[j++] = stack[top--];
			stack[++top] = c;
		}
	}
	
	while (top != -1)
		postfix[j++] = stack[top--];
	
	postfix[j] = 0;
	sort_vars();
}

// ====================== 后缀表达式求值 ======================
bool eval(char *postfix, bool val[]) {
	bool stack[MAX_EXPR];
	int top = -1;
	
	for (int i = 0; postfix[i]; i++) {
		char c = postfix[i];
		
		if (isalpha(c)) {
			int idx = 0;
			while (var_list[idx] != c) idx++;
			stack[++top] = val[idx];
		} else if (c == '!') {
			stack[top] = !stack[top];
		} else {
			bool b = stack[top--];
			bool a = stack[top--];
			stack[++top] = calc(a, b, c);
		}
	}
	return stack[top];
}

// ====================== 生成真值表 ======================
void make_table(char *postfix, bool res[]) {
	int n = 1 << var_cnt;
	
	for (int i = 0; i < n; i++) {
		bool val[MAX_VAR];
		for (int j = 0; j < var_cnt; j++)
			val[j] = (i >> (var_cnt - 1 - j)) & 1;
		res[i] = eval(postfix, val);
	}
}

// ====================== 打印真值表 ======================
void show_table(char *expr, bool res[]) {
	int n = 1 << var_cnt;
	printf("\n真值表:\n");
	for (int i = 0; i < var_cnt; i++)
		printf("%c ", var_list[i]);
	printf("| %s\n", expr);
	printf("----------------------\n");
	for (int i = 0; i < n; i++) {
		for (int j = 0; j < var_cnt; j++)
			printf("%d ", (i >> (var_cnt - 1 - j)) & 1);
		printf("| %d\n", res[i]);
	}
}

// ====================== 判断公式类型 ======================
const char *type(bool res[]) {
	int n = 1 << var_cnt;
	bool all_true = true, all_false = true;
	for (int i = 0; i < n; i++) {
		if (!res[i]) all_true = false;
		if (res[i]) all_false = false;
	}
	if (all_true) return "永真式";
	if (all_false) return "永假式";
	return "可满足式";
}

// ====================== 主析取范式 ======================
void dnf(bool res[], char s[]) {
	s[0] = 0;
	int n = 1 << var_cnt;
	bool first = true;
	for (int i = 0; i < n; i++) {
		if (res[i]) {
			if (!first) strcat(s, " ∨ ");
			first = false;
			strcat(s, "(");
			for (int j = 0; j < var_cnt; j++) {
				int v = (i >> (var_cnt - 1 - j)) & 1;
				if (j > 0) strcat(s, " ∧ ");
				if (v)
					sprintf(s + strlen(s), "%c", var_list[j]);
				else
					sprintf(s + strlen(s), "~%c", var_list[j]);
			}
			strcat(s, ")");
		}
	}
	if (s[0] == 0) strcpy(s, "0");
}

// ====================== 主合取范式 ======================
void cnf(bool res[], char s[]) {
	s[0] = 0;
	int n = 1 << var_cnt;
	bool first = true;
	for (int i = 0; i < n; i++) {
		if (!res[i]) {
			if (!first) strcat(s, " ∧ ");
			first = false;
			strcat(s, "(");
			for (int j = 0; j < var_cnt; j++) {
				int v = (i >> (var_cnt - 1 - j)) & 1;
				if (j > 0) strcat(s, " ∨ ");
				if (!v)
					sprintf(s + strlen(s), "%c", var_list[j]);
				else
					sprintf(s + strlen(s), "~%c", var_list[j]);
			}
			strcat(s, ")");
		}
	}
	if (s[0] == 0) strcpy(s, "1");
}

// ====================== 重置 ======================
void reset() {
	var_cnt = 0;
	memset(var_list, 0, sizeof(var_list));
}

// ====================== 主函数 ======================
int main() {
	char expr[MAX_EXPR], post[MAX_EXPR];
	bool res[MAX_ROW];
	char dnf_str[MAX_EXPR], cnf_str[MAX_EXPR];
	
	printf("离散数学命题逻辑实验\n");
	reset();
	
	printf("请输入公式: ");
	fgets(expr, MAX_EXPR, stdin);
	expr[strcspn(expr, "\n")] = 0;
	
	infix2postfix(expr, post);
	make_table(post, res);
	show_table(expr, res);
	
	printf("\n类型: %s\n", type(res));
	
	dnf(res, dnf_str);
	cnf(res, cnf_str);
	
	printf("\n主析取范式: %s\n", dnf_str);
	printf("主合取范式: %s\n", cnf_str);
	
	return 0;
}
