import Init

/-! Character-code facts about the ordinary space. -/

namespace NumStability.HDP.SemanticSupport

theorem ordinary_space_toNat : (' ' : Char).toNat = 32 := by
  decide

theorem ordinary_space_ofNat : Char.ofNat 32 = (' ' : Char) := by
  decide

theorem ordinary_space_code_valid : Nat.isValidChar 32 := by
  decide

end NumStability.HDP.SemanticSupport
