# This file is part of the materials accompanying the book
# "Mathematical Logic through Python" by Gonczarowski and Nisan,
# Cambridge University Press. Book site: www.LogicThruPython.org
# (c) Yannai A. Gonczarowski and Noam Nisan, 2017-2022
# File name: propositions/syntax.py

"""Syntactic handling of propositional formulas."""

from __future__ import annotations
from functools import lru_cache
from typing import Mapping, Optional, Set, Tuple, Union

from logic_utils import frozen, memoized_parameterless_method

@lru_cache(maxsize=100) # Cache the return value of is_variable
def is_variable(string: str) -> bool:
    """Checks if the given string is a variable name.

    Parameters:
        string: string to check.

    Returns:
        ``True`` if the given string is a variable name, ``False`` otherwise.
    """
    return string[0] >= 'p' and string[0] <= 'z' and \
           (len(string) == 1 or string[1:].isdecimal())

@lru_cache(maxsize=100) # Cache the return value of is_constant
def is_constant(string: str) -> bool:
    """Checks if the given string is a constant.

    Parameters:
        string: string to check.

    Returns:
        ``True`` if the given string is a constant, ``False`` otherwise.
    """
    return string == 'T' or string == 'F'

@lru_cache(maxsize=100) # Cache the return value of is_unary
def is_unary(string: str) -> bool:
    """Checks if the given string is a unary operator.

    Parameters:
        string: string to check.

    Returns:
        ``True`` if the given string is a unary operator, ``False`` otherwise.
    """
    return string == '~'

@lru_cache(maxsize=100) # Cache the return value of is_binary
def is_binary(string: str) -> bool:
    """Checks if the given string is a binary operator.

    Parameters:
        string: string to check.

    Returns:
        ``True`` if the given string is a binary operator, ``False`` otherwise.
    """
    return string == '&' or string == '|' or string == '->'
    # For Chapter 3:
    # return string in {'&', '|',  '->', '+', '<->', '-&', '-|'}

@frozen
class Formula:
    """An immutable propositional formula in tree representation, composed from
    variable names, and operators applied to them.

    Attributes:
        root (`str`): the constant, variable name, or operator at the root of
            the formula tree.
        first (`~typing.Optional`\\[`Formula`]): the first operand of the root,
            if the root is a unary or binary operator.
        second (`~typing.Optional`\\[`Formula`]): the second operand of the
            root, if the root is a binary operator.
    """
    root: str
    first: Optional[Formula]
    second: Optional[Formula]

    def __init__(self, root: str, first: Optional[Formula] = None,
                 second: Optional[Formula] = None):
        """Initializes a `Formula` from its root and root operands.

        Parameters:
            root: the root for the formula tree.
            first: the first operand for the root, if the root is a unary or
                binary operator.
            second: the second operand for the root, if the root is a binary
                operator.
        """
        if is_variable(root) or is_constant(root):
            assert first is None and second is None
            self.root = root
        elif is_unary(root):
            assert first is not None and second is None
            self.root, self.first = root, first
        else:
            assert is_binary(root)
            assert first is not None and second is not None
            self.root, self.first, self.second = root, first, second

    @memoized_parameterless_method
    def __repr__(self) -> str:
        if is_variable(self.root) or is_constant(self.root):
            return self.root
        if is_unary(self.root):
            return self.root + repr(self.first)
        return '(' + repr(self.first) + self.root + repr(self.second) + ')'
        # Task 1.1

    def __eq__(self, other: object) -> bool:
        """Compares the current formula with the given one.

        Parameters:
            other: object to compare to.

        Returns:
            ``True`` if the given object is a `Formula` object that equals the
            current formula, ``False`` otherwise.
        """
        return isinstance(other, Formula) and str(self) == str(other)

    def __ne__(self, other: object) -> bool:
        """Compares the current formula with the given one.

        Parameters:
            other: object to compare to.

        Returns:
            ``True`` if the given object is not a `Formula` object or does not
            equal the current formula, ``False`` otherwise.
        """
        return not self == other

    def __hash__(self) -> int:
        return hash(str(self))

    @memoized_parameterless_method
    def variables(self) -> Set[str]:
        if is_variable(self.root):
            return {self.root}
        result = set()
        if hasattr(self, 'first') and self.first is not None:
            result |= self.first.variables()
        if hasattr(self, 'second') and self.second is not None:
            result |= self.second.variables()
        return result

        # Task 1.2

    @memoized_parameterless_method
    def operators(self) -> Set[str]:
        result = set()
        if is_constant(self.root) or is_unary(self.root) or is_binary(self.root):
            result.add(self.root)
        if hasattr(self, 'first') and self.first is not None:
            result |= self.first.operators()
        if hasattr(self, 'second') and self.second is not None:
            result |= self.second.operators()
        return result

        # Task 1.3
        
    @staticmethod
    def _parse_prefix(string: str) -> Tuple[Union[Formula, None], str]:
        if string == '':
            return None, 'unexpected end of input'

        c = string[0]

        if is_variable(c):
            i = 1
            while i < len(string) and string[i].isdigit():
                i += 1
            return Formula(string[:i]), string[i:]

        if is_constant(c):
            return Formula(c), string[1:]

        if is_unary(c):
            sub, rest = Formula._parse_prefix(string[1:])
            if sub is None:
                return None, rest
            return Formula('~', sub), rest

        if c == '(':
            left, rest = Formula._parse_prefix(string[1:])
            if left is None:
                return None, rest

            op = None
            for candidate in ('->', '&', '|'):
                if rest.startswith(candidate):
                    op = candidate
                    rest = rest[len(candidate):]
                    break
            if op is None:
                return None, 'expected operator'

            right, rest = Formula._parse_prefix(rest)
            if right is None:
                return None, rest

            if not rest.startswith(')'):
                return None, 'missing closing parenthesis'

            return Formula(op, left, right), rest[1:]

        return None, 'invalid start'

        # Task 1.4

    @staticmethod
    def is_formula(string: str) -> bool:
        parsed, rest = Formula._parse_prefix(string)
        return parsed is not None and rest == ''

        # Task 1.5
        
    @staticmethod
    def parse(string: str) -> Formula:
        assert Formula.is_formula(string)
        parsed, rest = Formula._parse_prefix(string)
        return parsed

        # Task 1.6

    def polish(self) -> str:
        if is_variable(self.root) or is_constant(self.root):
            return self.root
        if is_unary(self.root):
            return self.root + self.first.polish()
        return self.root + self.first.polish() + self.second.polish()

        # Optional Task 1.7

    @staticmethod
    def parse_polish(string: str) -> Formula:
        def parse_at(i):
            c = string[i]
            if is_variable(c) or is_constant(c):
                j = i + 1
                while j < len(string) and string[j].isdigit():
                    j += 1
                return Formula(string[i:j]), j
            if is_unary(c):
                sub, nxt = parse_at(i + 1)
                return Formula('~', sub), nxt
            if is_binary(c):
                left, nxt1 = parse_at(i + 1)
                right, nxt2 = parse_at(nxt1)
                return Formula(c, left, right), nxt2
            raise ValueError('invalid polish formula')

        result, pos = parse_at(0)
        if pos != len(string):
            raise ValueError('extra characters after polish formula')
        return result

        # Optional Task 1.8

    def substitute_variables(self, substitution_map: Mapping[str, Formula]) -> \
            Formula:
        """Substitutes in the current formula, each variable name `v` that is a
        key in `substitution_map` with the formula `substitution_map[v]`.

        Parameters:
            substitution_map: mapping defining the substitutions to be
                performed.

        Returns:
            The formula resulting from performing all substitutions. Only
            variable name occurrences originating in the current formula are
            substituted (i.e., variable name occurrences originating in one of
            the specified substitutions are not subjected to additional
            substitutions).

        Examples:
            >>> Formula.parse('((p->p)|r)').substitute_variables(
            ...     {'p': Formula.parse('(q&r)'), 'r': Formula.parse('p')})
            (((q&r)->(q&r))|p)
        """
        for variable in substitution_map:
            assert is_variable(variable)
        # Task 3.3

    def substitute_operators(self, substitution_map: Mapping[str, Formula]) -> \
            Formula:
        """Substitutes in the current formula, each constant or operator `op`
        that is a key in `substitution_map` with the formula
        `substitution_map[op]` applied to its (zero or one or two) operands,
        where the first operand is used for every occurrence of ``'p'`` in the
        formula and the second for every occurrence of ``'q'``.

        Parameters:
            substitution_map: mapping defining the substitutions to be
                performed.

        Returns:
            The formula resulting from performing all substitutions. Only
            operator occurrences originating in the current formula are
            substituted (i.e., operator occurrences originating in one of the
            specified substitutions are not subjected to additional
            substitutions).

        Examples:
            >>> Formula.parse('((x&y)&~z)').substitute_operators(
            ...     {'&': Formula.parse('~(~p|~q)')})
            ~(~~(~x|~y)|~~z)
        """
        for operator in substitution_map:
            assert is_constant(operator) or is_unary(operator) or \
                   is_binary(operator)
            assert substitution_map[operator].variables().issubset({'p', 'q'})
        # Task 3.4
