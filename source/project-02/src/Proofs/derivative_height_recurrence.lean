import Proofs.derivation_valuation_recurrence

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

private theorem foldl_height_recurrence (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (ι : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (type_c : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (hM : M.good_hypothesis ι type_c y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.R) * type_c.d u +
        (p.2 : Ω) * type_c.d (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.R)) * u)
        (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y A / gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ) ^ (k + 1)) =
      gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (iterate_step_operator M l A k) /
        gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [iterate_step_operator]
  | cons p l ih =>
    rw [List.foldl_cons, valuation_recurrence_step M ι type_c y hM, ih]
    simp only [iterate_step_operator, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem iterated_derivative_height_bound_height_bound_transcendence (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (ι : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (type_c : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (hM : M.good_hypothesis ι type_c y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    type_c.map_complement_finset (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.R)) N m
        (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y A / gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ)) =
      gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (double_iterate_step_operator M N m A) /
        gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length = N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := foldl_height_recurrence M ι type_c y hM ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end bounded_height_framework.height_bound_transcendence
