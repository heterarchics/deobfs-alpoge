module

public import Proofs.matrix_word_quotient_entropy

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3}

def entropy_decomposition_matrix_word_quotient_entropy_3 (u : matroid_isomorphism A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.step_family),
    zmod_char_group_homomorphism (matrix_step_filtration_foundations.singletons_iInf U) (fintype_submodule_property fun j => base_case_is_good (hU j)) = u ∧
      ∑ j, Real.binEntropy (finite_strict_complete_distance.theta_log_map (U j)) = h

theorem entropy_decomposition_matrix_word_quotient_entropy_3.integrable_zero_2 : entropy_decomposition_matrix_word_quotient_entropy_3 (0 : matroid_isomorphism A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), empty_index_map_is_zero _, by simp⟩

theorem entropy_decomposition_matrix_word_quotient_entropy_3.approximate_function {U : A.M.Sub Unit} (hU : U ∈ A.step_family) :
    entropy_decomposition_matrix_word_quotient_entropy_3 (zmod_char_group_homomorphism U (base_case_is_good hU)) (Real.binEntropy (finite_strict_complete_distance.theta_log_map U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU,
    quotient_congruence (matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun _ => by rw [matrix_step_filtration_foundations.pi_mem_iff_forall, Unique.forall_iff]) _ _, by simp⟩

theorem entropy_decomposition_matrix_word_quotient_entropy_3.add {u u' : matroid_isomorphism A} {h h' : ℝ} (hu : entropy_decomposition_matrix_word_quotient_entropy_3 u h) (hu' : entropy_decomposition_matrix_word_quotient_entropy_3 u' h') :
    entropy_decomposition_matrix_word_quotient_entropy_3 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    quotient_congruence (matrix_word_quotient_entropy.pi_sum_elim_submodule_reindex_membership U U') _ _, Fintype.sum_sum_type _⟩

theorem entropy_decomposition_matrix_word_quotient_entropy_3.entropy_scalar_mult {u : matroid_isomorphism A} {h : ℝ} (hu : entropy_decomposition_matrix_word_quotient_entropy_3 u h) (n : ℕ) : entropy_decomposition_matrix_word_quotient_entropy_3 (n • u) (n * h) := by
  induction n with
  | zero => simpa using entropy_decomposition_matrix_word_quotient_entropy_3.integrable_zero_2
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem growth_bound_structure.entropy_le_of_eq_shift {a b u t : matroid_isomorphism A} {v h : ℝ} (base_result_concludes_main_package : growth_bound_structure a b v) (hu : entropy_decomposition_matrix_word_quotient_entropy_3 u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, boolean_component_weight⟩ := base_result_concludes_main_package
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using matroid_isomorphism.lift_equiv with | _ θ T hT
  obtain ⟨f, hf⟩ := quotient_eq_iff_equiv.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk => by
    refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hk)) ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : decomposition_data_submodule_elimination_and_entropy_3 A _ _ _ _ _).evaluate_at_flat_nonpositive
  simp only [decomposition_data_submodule_elimination_and_entropy_3.power_param] at hc
  simp only [matrix_word_data.val] at boolean_component_weight
  linarith

theorem nsmul_cancel_right {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

theorem growth_bound_structure.q_bound_via_relation {a b u t c : matroid_isomorphism A} {v h : ℝ} (base_result_concludes_main_package : growth_bound_structure a b v) (hu : entropy_decomposition_matrix_word_quotient_entropy_3 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := growth_bound_structure.identity_2 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((base_result_concludes_main_package.entropy_scalar_mult n).add hw).entropy_le_of_eq_shift (hu.entropy_scalar_mult n) (t := n • t) ?_
    have := nsmul_cancel_right e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

abbrev fast_growing_structure (A : matroid_structure_entropy_decomposition_determinant_3) : Type 1 := Algebra.GrothendieckAddGroup (matroid_isomorphism A)
abbrev to_onnf_abbrev : matroid_isomorphism A →+ fast_growing_structure A := Algebra.GrothendieckAddGroup.of

theorem quotient_eq_iff_exists_add {a b : matroid_isomorphism A} : to_onnf_abbrev a = to_onnf_abbrev b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ => ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ => ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

def bounded_by_decomposition (x : fast_growing_structure A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, growth_bound_structure a b v ∧ entropy_decomposition_matrix_word_quotient_entropy_3 u h ∧ x = to_onnf_abbrev b + to_onnf_abbrev u - (to_onnf_abbrev a + to_onnf_abbrev t) ∧ γ ≤ v - h

theorem bounded_by_decomposition.integrable_zero_2 : bounded_by_decomposition (0 : fast_growing_structure A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, growth_bound_structure.integrable_zero_2, entropy_decomposition_matrix_word_quotient_entropy_3.integrable_zero_2, by simp, by simp⟩

theorem bounded_by_decomposition.add {x y : fast_growing_structure A} {γ δ : ℝ} (hx : bounded_by_decomposition x γ) (hy : bounded_by_decomposition y δ) :
    bounded_by_decomposition (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, base_result_concludes_main_package, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', h_is_open, hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', base_result_concludes_main_package.add h_is_open, hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem bounded_by_decomposition.entropy_scalar_mult {x : fast_growing_structure A} {γ : ℝ} (hx : bounded_by_decomposition x γ) (n : ℕ) : bounded_by_decomposition (n • x) (n * γ) := by
  induction n with
  | zero => simpa using bounded_by_decomposition.integrable_zero_2
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem bounded_by_decomposition.graph_is_open {a b : matroid_isomorphism A} {v : ℝ} (h : growth_bound_structure a b v) : bounded_by_decomposition (to_onnf_abbrev b - to_onnf_abbrev a) v :=
  ⟨a, b, 0, 0, v, 0, h, entropy_decomposition_matrix_word_quotient_entropy_3.integrable_zero_2, by simp, by simp⟩

theorem bounded_by_decomposition.entropy_dual_neg {u : matroid_isomorphism A} {h : ℝ} (hu : entropy_decomposition_matrix_word_quotient_entropy_3 u h) : bounded_by_decomposition (to_onnf_abbrev u) (-h) :=
  ⟨0, 0, u, 0, 0, h, growth_bound_structure.integrable_zero_2, hu, by simp, by simp⟩

theorem bounded_by_decomposition.neg_2 (t : matroid_isomorphism A) : bounded_by_decomposition (-to_onnf_abbrev t) 0 :=
  ⟨0, 0, 0, t, 0, 0, growth_bound_structure.integrable_zero_2, entropy_decomposition_matrix_word_quotient_entropy_3.integrable_zero_2, by simp, by simp⟩

theorem bounded_by_decomposition.error_term_nonpositive {γ : ℝ} (h : bounded_by_decomposition (0 : fast_growing_structure A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', base_result_concludes_main_package, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, quotient_eq_iff_exists_add] at e
  obtain ⟨c, hc⟩ := e
  linarith [base_result_concludes_main_package.q_bound_via_relation hu hc]

end entropy_decomposition_determinant.matrix_word_quotient_entropy
