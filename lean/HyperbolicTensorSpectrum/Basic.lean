import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank

namespace HyperbolicTensorSpectrum

theorem smoke_logb_two : Real.logb 2 2 = 1 :=
  Real.logb_self_eq_one (by norm_num)

end HyperbolicTensorSpectrum
