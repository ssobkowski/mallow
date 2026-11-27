-- Luau up to at least 0.720 compiles the trailing `continue` as a jump past the
-- CLOSEUPVALS of the loop body, so `x` stays open on its register. In the next
-- iteration `pass(1, 2, 3)` writes its second result into that register, and
-- `get` observes it. The `print` before the loop writes the register of `x`,
-- which mallow reads when it opens the cell of `x` ahead of the loop.
local function pass(...)
    return ...
end

local get
local i = 0
print(pass(1, 2, 3, 4))
repeat
    i += 1
    local seen
    print(pass(1, 2, 3))
    if get then
        seen = get()
    end
    print(i, seen)
    if i > 2 then
        continue
    end
    local a, b = i, i
    local x = a * 10 + b
    get = function()
        return x
    end
    x += 1
    continue
until i >= 4
