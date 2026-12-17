module

public import Proofs.matrix_word_quotient_entropy

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open adelic_structure

variable {A : adelic_structure}

def entropy_decomposition_matrix_word_quotient_entropy_2 (u : matroid_isomorphism A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.step_family),
    mk_word (matrix_step_filtration_foundations.singletons_iInf U) (vanishing_pi_subunit fun j => filter_implies_vanishing (hU j)) = u ∧ ∑ j, Real.binEntropy (finite_strict_complete_distance.log_cubed_bound (U j)) = h

theorem entropy_decomposition_matrix_word_quotient_entropy_2.zero_2 : entropy_decomposition_matrix_word_quotient_entropy_2 (0 : matroid_isomorphism A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, quotient_of_empty_index_is_zero _, by simp⟩

theorem entropy_decomposition_matrix_word_quotient_entropy_2.succ_construction {U : A.M.Sub Unit} (hU : U ∈ A.step_family) :
    entropy_decomposition_matrix_word_quotient_entropy_2 (mk_word U (filter_implies_vanishing hU)) (Real.binEntropy (finite_strict_complete_distance.log_cubed_bound U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, mk_word_eq_of_eq (pi_unit_const U) _ _, by simp⟩

theorem entropy_decomposition_matrix_word_quotient_entropy_2.add {u u' : matroid_isomorphism A} {h h' : ℝ} (hu : entropy_decomposition_matrix_word_quotient_entropy_2 u h) (hu' : entropy_decomposition_matrix_word_quotient_entropy_2 u' h') : entropy_decomposition_matrix_word_quotient_entropy_2 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', mk_word_eq_of_eq (map_sum_elim_distributes U U') _ _,
    Fintype.sum_sum_type _⟩

theorem entropy_decomposition_matrix_word_quotient_entropy_2.le_integer_shift {u : matroid_isomorphism A} {h : ℝ} (hu : entropy_decomposition_matrix_word_quotient_entropy_2 u h) (n : ℕ) : entropy_decomposition_matrix_word_quotient_entropy_2 (n • u) (n * h) := by
  induction n with
  | zero => simpa using entropy_decomposition_matrix_word_quotient_entropy_2.zero_2
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem pair_valuation_existence.entropy_upper_bound_matrix_word_quotient_entropy {a b u t : matroid_isomorphism A} {v h : ℝ} (base_result_concludes_main_package : pair_valuation_existence a b v) (hu : entropy_decomposition_matrix_word_quotient_entropy_2 u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, boolean_component_weight⟩ := base_result_concludes_main_package
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using matroid_isomorphism.ite_one_zero with | _ θ T hT
  obtain ⟨f, hf⟩ := mk_word_eq_iff.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := decomposition_data_submodule_elimination_and_entropy_2.defect_nonpositive ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem nsmul_add_cancellation {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem pair_valuation_existence.entropy_bound_with_cancellation {a b u t c : matroid_isomorphism A} {v h : ℝ} (base_result_concludes_main_package : pair_valuation_existence a b v) (hu : entropy_decomposition_matrix_word_quotient_entropy_2 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := pair_valuation_existence.Le_refl c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((base_result_concludes_main_package.le_integer_shift n).add hw).entropy_upper_bound_matrix_word_quotient_entropy (t := n • t) (hu.le_integer_shift n) ?_
    have h₁ := nsmul_add_cancellation e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev witt_vector_filtration_condition_witt_filtration_ideal_properties (A : adelic_structure) : Type 1 := Algebra.GrothendieckAddGroup (matroid_isomorphism A)
abbrev full_step_window_sub : matroid_isomorphism A →+ witt_vector_filtration_condition_witt_filtration_ideal_properties A := Algebra.GrothendieckAddGroup.of

theorem embed_eq_iff_exists_add_eq {a b : matroid_isomorphism A} : full_step_window_sub a = full_step_window_sub b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (matroid_isomorphism A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def bounded_by_decomposition (x : witt_vector_filtration_condition_witt_filtration_ideal_properties A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, pair_valuation_existence a b v ∧ entropy_decomposition_matrix_word_quotient_entropy_2 u h ∧ x = full_step_window_sub b + full_step_window_sub u - (full_step_window_sub a + full_step_window_sub t) ∧ γ ≤ v - h

theorem bounded_by_decomposition.zero_2 : bounded_by_decomposition (0 : witt_vector_filtration_condition_witt_filtration_ideal_properties A) 0 := ⟨0, 0, 0, 0, 0, 0, .zero_2, .zero_2, by simp, by simp⟩

theorem bounded_by_decomposition.add {x y : witt_vector_filtration_condition_witt_filtration_ideal_properties A} {γ δ : ℝ} (hx : bounded_by_decomposition x γ) (hy : bounded_by_decomposition y δ) : bounded_by_decomposition (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem bounded_by_decomposition.le_integer_shift {x : witt_vector_filtration_condition_witt_filtration_ideal_properties A} {γ : ℝ} (hx : bounded_by_decomposition x γ) (n : ℕ) : bounded_by_decomposition (n • x) (n * γ) := by
  induction n with
  | zero => simpa using bounded_by_decomposition.zero_2
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem bounded_by_decomposition.per_col_indicator {a b : matroid_isomorphism A} {v : ℝ} (h : pair_valuation_existence a b v) : bounded_by_decomposition (full_step_window_sub b - full_step_window_sub a) v :=
  ⟨a, b, 0, 0, v, 0, h, .zero_2, by simp, by simp⟩

theorem bounded_by_decomposition.exists_independent_single_family {u : matroid_isomorphism A} {h : ℝ} (hu : entropy_decomposition_matrix_word_quotient_entropy_2 u h) : bounded_by_decomposition (full_step_window_sub u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .zero_2, hu, by simp, by simp⟩

theorem bounded_by_decomposition.tag_negate (t : matroid_isomorphism A) : bounded_by_decomposition (-full_step_window_sub t) 0 := ⟨0, 0, 0, t, 0, 0, .zero_2, .zero_2, by simp, by simp⟩

theorem bounded_by_decomposition.quantity_E_nonpositive {γ : ℝ} (h : bounded_by_decomposition (0 : witt_vector_filtration_condition_witt_filtration_ideal_properties A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, embed_eq_iff_exists_add_eq] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.entropy_bound_with_cancellation h₂ e]

end entropy_decomposition_determinant.matrix_word_quotient_entropy
