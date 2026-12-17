import Proofs.lattice_condition_witness

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.LT.R
open CartanMatrix
set_option synthInstance.maxSize 1000
theorem A5_24_16_property : bounded_commutator_data (A 5) 24 16 := real_commutation_property 6 [1,3]
  [[5,4,3,2,1],[4,8,6,4,2],[3,6,9,6,3],[2,4,6,8,4],[1,2,3,4,5]] (by decide +kernel)
theorem D5_24_16_property : bounded_commutator_data (D 5) 24 16 := real_commutation_property 4 []
  [[4,4,4,2,2],[4,8,8,4,4],[4,8,12,6,6],[2,4,6,5,3],[2,4,6,3,5]] (by decide +kernel)
theorem A6_24_16_and_36_27_property : bounded_commutator_data (A 6) 24 16 ∧ bounded_commutator_data (A 6) 36 27 := ⟨real_commutation_property 7 []
  [[6,5,4,3,2,1],[5,10,8,6,4,2],[4,8,12,9,6,3],[3,6,9,12,8,4],[2,4,6,8,10,5],[1,2,3,4,5,6]] (by decide +kernel), real_commutation_property 7 []
  [[6,5,4,3,2,1],[5,10,8,6,4,2],[4,8,12,9,6,3],[3,6,9,12,8,4],[2,4,6,8,10,5],[1,2,3,4,5,6]] (by decide +kernel)⟩
theorem D6_24_16_and_36_27_property : bounded_commutator_data (D 6) 24 16 ∧ bounded_commutator_data (D 6) 36 27 := ⟨real_commutation_property 2 []
  [[2,2,2,2,1,1],[2,4,4,4,2,2],[2,4,6,6,3,3],[2,4,6,8,4,4],[1,2,3,4,3,2],[1,2,3,4,2,3]] (by decide +kernel), real_commutation_property 2 [4,5]
  [[2,2,2,2,1,1],[2,4,4,4,2,2],[2,4,6,6,3,3],[2,4,6,8,4,4],[1,2,3,4,3,2],[1,2,3,4,2,3]] (by decide +kernel)⟩
theorem E6_24_16_and_36_27_property : bounded_commutator_data E₆ 24 16 ∧ bounded_commutator_data E₆ 36 27 := ⟨real_commutation_property 3 [0,5]
  [[4,3,5,6,4,2],[3,6,6,9,6,3],[5,6,10,12,8,4],[6,9,12,18,12,6],[4,6,8,12,10,5],[2,3,4,6,5,4]] (by decide +kernel), real_commutation_property 3 []
  [[4,3,5,6,4,2],[3,6,6,9,6,3],[5,6,10,12,8,4],[6,9,12,18,12,6],[4,6,8,12,10,5],[2,3,4,6,5,4]] (by decide +kernel)⟩
theorem A7_36_27_property : bounded_commutator_data (A 7) 36 27 := real_commutation_property 8 [1,5]
  [[7,6,5,4,3,2,1],[6,12,10,8,6,4,2],[5,10,15,12,9,6,3],[4,8,12,16,12,8,4],[3,6,9,12,15,10,5],[2,4,6,8,10,12,6],[1,2,3,4,5,6,7]] (by decide +kernel)
theorem d7_bounded_commutator_data_36_27 : bounded_commutator_data (D 7) 36 27 := real_commutation_property 4 []
  [[4,4,4,4,4,2,2],[4,8,8,8,8,4,4],[4,8,12,12,12,6,6],[4,8,12,16,16,8,8],[4,8,12,16,20,10,10],[2,4,6,8,10,7,5],[2,4,6,8,10,5,7]] (by decide +kernel)
theorem e7_bounded_commutator_data_36_27 : bounded_commutator_data E₇ 36 27 := real_commutation_property 2 [6]
  [[4,4,6,8,6,4,2],[4,7,8,12,9,6,3],[6,8,12,16,12,8,4],[8,12,16,24,18,12,6],[6,9,12,18,15,10,5],[4,6,8,12,10,8,4],[2,3,4,6,5,4,3]] (by decide +kernel)

end almost_complex_lattice_automorphic.LT.R
