import pytest
from run_controls import EXPECTED, check


@pytest.mark.parametrize('name', EXPECTED)
def test_control(name):
    check(name)
