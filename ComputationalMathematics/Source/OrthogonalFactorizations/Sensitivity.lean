-- ComputationalMathematics/Source/OrthogonalFactorizations/Sensitivity.lean
--
-- Import-only sensitivity aggregate completed at R11 integration.
--
-- This path remains the family entry point. Its former declarations moved
-- unchanged to `Sensitivity.Bounds.Results`, while the aggregate also exports
-- the canonical `Sensitivity.Closure` descendant.

import ComputationalMathematics.Source.OrthogonalFactorizations.Sensitivity.Bounds.Results
import ComputationalMathematics.Source.OrthogonalFactorizations.Sensitivity.Closure

/-!
# Sensitivity

Declaration-free complete aggregate for the sensitivity family.
It preserves the historical entry point while exposing every canonical
descendant.
-/
