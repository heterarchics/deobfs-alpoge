module
public import Proofs.height_limit_bound
import Proofs.shift_monotone_convexity
import Proofs.submodule_relation_cauchy
import Proofs.submodule_relation_lattice
import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant

variable (T : ring_like_structure_on_relation)

def is_unit_sub (Λ : T.Sub Unit) : Prop := Λ ∈ T.L Unit ∧ ∃ φ, T.main_estimates_and_descent Λ φ

namespace ring_like_structure_on_relation

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem unit_in_cone : T.o ∈ T.C Unit := by
  have h := T.pointwise_bound Unit (T.o_in_C_unit Unit)
  rwa [entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id] at h

theorem unit_sub_witness_nonneg (h : is_unit_sub T Λ) : ∃ ψ, 0 ≤ ψ ∧ T.main_estimates_and_descent Λ ψ := by
  obtain ⟨φ, h1, h2⟩ := h.2
  refine ⟨max φ 0, le_max_right _ _, ?_, ?_⟩
  · exact (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (le_max_left φ 0) unit_in_cone).trans h1
  · exact h2.trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (neg_le_neg (le_max_left φ 0)) unit_in_cone)

theorem shift_inequality_upper (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.main_estimates_and_descent Λ ψ) (a : ℝ) :
    T.power_2 (a + ψ) (T.o.pow ι) ≤ T.power_2 a (Λ.pow ι) := by
  have h_pow_in_circ : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  have h_log_height_5 : Λ.pow ι ∈ T.C ι := T.pointwise_bound ι (admissible_lattice_structure_entropy_decomposition_determinant_3.pow_mem_closed hΛ)
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 a ψ h_pow_in_circ]
  refine (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff a (T.power_in_span_2 ψ _ h_pow_in_circ) h_log_height_5).mpr ?_
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.translate_pow_commutes ψ unit_in_cone]
  exact entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hb.1

theorem shift_inequality_lower (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.main_estimates_and_descent Λ ψ) (a : ℝ) :
    T.power_2 a (Λ.pow ι) ≤ T.power_2 (a - ψ) (T.o.pow ι) := by
  have h_pow_in_circ : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  have h_log_height_5 : Λ.pow ι ∈ T.C ι := T.pointwise_bound ι (admissible_lattice_structure_entropy_decomposition_determinant_3.pow_mem_closed hΛ)
  rw [sub_eq_add_neg, entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 a (-ψ) h_pow_in_circ]
  refine (entropy_decomposition_determinant.ring_like_structure_on_relation.strict_mono_iff a h_log_height_5 (T.power_in_span_2 (-ψ) _ h_pow_in_circ)).mpr ?_
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.translate_pow_commutes (-ψ) unit_in_cone]
  exact entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hb.2

theorem pow_mem_lattice (h : is_unit_sub T Λ) (ι : Type) [Fintype ι] : Λ.pow ι ∈ T.L ι :=
  admissible_lattice_structure_entropy_decomposition_determinant_3.pow_mem_closed h.1

theorem unit_sub_rel_finite (h : is_unit_sub T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    T.rel A (Λ.pow ι) ≠ ∞ ∧ T.rel (Λ.pow ι) A ≠ ∞ :=
  ⟨admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite ⟨A, hA⟩ ⟨_, pow_mem_lattice h ι⟩, admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite ⟨_, pow_mem_lattice h ι⟩ ⟨A, hA⟩⟩

theorem shift_first_component (s : ℝ) {A : T.Sub ι} (hA : A ∈ T.L ι) : (T.shift s ι ⟨A, hA⟩).1 = T.power_2 (-s) A := by
  rw [T.h_power_shift (-s) ⟨A, hA⟩, neg_neg]

theorem shift_pow_bound_and_rel (h : is_unit_sub T Λ) (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    Λ.pow ι ≤ (T.shift s ι ⟨_, pow_mem_lattice h ι⟩).1 ∧
      T.rel (T.shift s ι ⟨_, pow_mem_lattice h ι⟩).1 (Λ.pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have hP := pow_mem_lattice h ι
  have h_transpose_commute : Λ.pow ι ∈ T.C ι := T.pointwise_bound ι hP
  have hle : Λ.pow ι ≤ (T.shift s ι ⟨_, hP⟩).1 := by
    rw [shift_first_component s hP]
    have e : T.power_2 s (T.power_2 (-s) (Λ.pow ι)) = Λ.pow ι := by
      rw [← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 s (-s) h_transpose_commute, add_neg_cancel, entropy_decomposition_determinant.ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_transpose_commute]
    calc Λ.pow ι = T.power_2 s (T.power_2 (-s) (Λ.pow ι)) := e.symm
      _ ≤ T.power_2 (-s) (Λ.pow ι) := T.infl_bound_via s hs _ (T.power_in_span_2 (-s) _ h_transpose_commute)
  refine ⟨hle, ?_⟩
  have h1 := admissible_lattice_structure_entropy_decomposition_determinant_3.height_diff_eq_rel_diff_unfolded (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h2 := admissible_lattice_structure_entropy_decomposition_determinant_3.height_shift_all_s (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) (ι := ι) s ⟨_, hP⟩
  have h3 : T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1 = 0 := T.rel_zero_of_le hle
  have kernel_nonzero_2 := admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h4 : (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal = s * Fintype.card ι := by
    have h_coeff_eq_5 : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (T.shift s ι ⟨_, hP⟩).1 - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (Λ.pow ι) =
        (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1).toReal :=
      h1
    rw [h2, h3, ENNReal.toReal_zero] at h_coeff_eq_5
    linarith
  rw [← h4, ENNReal.ofReal_toReal kernel_nonzero_2]

theorem translate_join_distributes (h : is_unit_sub T Λ) (t φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    T.power_2 t S ⊔ T.power_2 φ (Λ.pow ι) = T.power_2 t (S ⊔ T.power_2 (φ - t) (Λ.pow ι)) := by
  have h_transpose_commute : Λ.pow ι ∈ T.C ι := T.pointwise_bound ι (pow_mem_lattice h ι)
  rw [entropy_decomposition_determinant.ring_like_structure_on_relation.sup_shift_lift_convexity t hS (T.power_in_span_2 _ _ h_transpose_commute), ← entropy_decomposition_determinant.ring_like_structure_on_relation.add_apply_2 t (φ - t) h_transpose_commute,
    show t + (φ - t) = φ by ring]

theorem join_translated_power_in_L (h : is_unit_sub T Λ) (φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    S ⊔ T.power_2 φ (Λ.pow ι) ∈ T.L ι := by
  obtain ⟨ψ, -, hb⟩ := unit_sub_witness_nonneg h
  have hW := T.sup_power_mem (φ + ψ) S hS
  have log_height_comp : T.power_2 φ (Λ.pow ι) ∈ T.L ι := entropy_decomposition_determinant.ring_like_structure_on_relation.eval_of_le_member_in_le φ (pow_mem_lattice h ι)
  have heq : S ⊔ T.power_2 φ (Λ.pow ι) = (S ⊔ T.power_2 (φ + ψ) (T.o.pow ι)) ⊔ T.power_2 φ (Λ.pow ι) := by
    rw [sup_assoc, sup_eq_right.mpr (shift_inequality_upper h.1 hb φ)]
  rw [heq]
  exact Sublattice.sup_mem hW log_height_comp

theorem rel_monotone_in_left (S S' : T.Sub ι) {A A' : T.Sub ι} (hA : A ≤ A') :
    T.rel (S ⊔ S' ⊔ A') (S' ⊔ A') ≤ T.rel (S ⊔ S' ⊔ A) (S' ⊔ A) := by
  have h := distance_structure_entropy_decomposition_determinant.rel_join_contract _ (S ⊔ S' ⊔ A) (S' ⊔ A) A'
  rwa [sup_assoc (S ⊔ S') A A', sup_assoc S' A A', sup_eq_right.mpr hA] at h

theorem rel_as_sup_of_translates_unit_sub_shifts_and_lattice_isometry (h : is_unit_sub T Λ) {S : T.Sub ι} (hS : S ∈ T.C ι) {S' : T.Sub ι}
    (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℕ, T.rel (S ⊔ S' ⊔ T.power_2 φ (Λ.pow ι)) (S' ⊔ T.power_2 φ (Λ.pow ι)) := by
  obtain ⟨ψ, -, hb⟩ := unit_sub_witness_nonneg h
  have h_pow_in_circ : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  rw [T.rel_pow_join_formula S hS S' hS']
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun n => ?_)
  · refine le_iSup_of_le (m + ⌈ψ⌉₊) (rel_monotone_in_left S S' ?_)
    refine (shift_inequality_lower h.1 hb _).trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time ?_ h_pow_in_circ)
    have := Nat.le_ceil ψ
    push_cast
    linarith
  · refine le_iSup_of_le ⌈(n : ℝ) + ψ⌉₊ (rel_monotone_in_left S S' ?_)
    exact (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (Nat.le_ceil _) h_pow_in_circ).trans (shift_inequality_upper h.1 hb _)

theorem decomposition_exists_unit_sub_shifts_and_lattice_isometry (h : is_unit_sub T Λ) (S : ℕ → T.Sub ι) (hL : ∀ n, S n ∈ T.L ι)
    (hS : ∀ n, S n = S (n + 1) ⊔ T.power_2 n (Λ.pow ι)) :
    ∃ A ∈ T.C ι, ∀ n : ℕ, A ⊔ T.power_2 n (Λ.pow ι) = S n := by
  obtain ⟨ψ, -, hb⟩ := unit_sub_witness_nonneg h
  have h_pow_in_circ : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
  have h_transpose_commute : Λ.pow ι ∈ T.C ι := T.pointwise_bound ι (pow_mem_lattice h ι)
  set k := ⌈ψ⌉₊ with hk
  have h_psi_eval : ψ ≤ k := Nat.le_ceil ψ
  have key : ∀ m : ℕ, T.power_2 ((m + k : ℕ) : ℝ) (Λ.pow ι) ≤ T.power_2 (m : ℝ) (T.o.pow ι) := fun m =>
    (shift_inequality_lower h.1 hb _).trans (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith) h_pow_in_circ)
  have low : ∀ n : ℕ, T.power_2 ((n + k : ℕ) : ℝ) (T.o.pow ι) ≤ T.power_2 (n : ℝ) (Λ.pow ι) := fun n =>
    (entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith) h_pow_in_circ).trans (shift_inequality_upper h.1 hb _)
  have hmem : ∀ m : ℕ, S (m + k) ⊔ T.power_2 (m : ℝ) (T.o.pow ι) ∈ T.L ι := fun m =>
    Sublattice.sup_mem (hL _) (entropy_decomposition_determinant.ring_like_structure_on_relation.eval_of_le_member_in_le _ (T.o_in_C_unit ι))
  have reduce_polynomial_identity_to_S : ∀ m : ℕ, S (m + k) ⊔ T.power_2 (m : ℝ) (T.o.pow ι) =
      S (m + 1 + k) ⊔ T.power_2 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ⊔ T.power_2 (m : ℝ) (T.o.pow ι) := by
    intro m
    have hm1 : T.power_2 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ≤ T.power_2 (m : ℝ) (T.o.pow ι) :=
      entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith) h_pow_in_circ
    rw [show m + 1 + k = m + k + 1 by omega, hS (m + k),
      sup_assoc (S (m + k + 1)) (T.power_2 ((m + k : ℕ) : ℝ) (Λ.pow ι)), sup_eq_right.mpr (key m),
      sup_assoc (S (m + k + 1)) (T.power_2 ((m + 1 : ℕ) : ℝ) (T.o.pow ι)), sup_eq_right.mpr hm1]
  obtain ⟨A, hA, h_a_2⟩ := T.limit (fun m => S (m + k) ⊔ T.power_2 (m : ℝ) (T.o.pow ι)) hmem reduce_polynomial_identity_to_S
  have h_witness_52 : ∀ n j : ℕ, S n = S (n + j) ⊔ T.power_2 (n : ℝ) (Λ.pow ι) := by
    intro n j
    induction j with
    | zero =>
      rw [Nat.add_zero, eq_comm, sup_eq_left]
      rw [hS n]
      exact le_sup_right
    | succ j ih =>
      have hj : T.power_2 ((n + j : ℕ) : ℝ) (Λ.pow ι) ≤ T.power_2 (n : ℝ) (Λ.pow ι) :=
        entropy_decomposition_determinant.ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith) h_transpose_commute
      rw [ih, hS (n + j), sup_assoc, sup_eq_right.mpr hj, Nat.add_assoc]
  refine ⟨A, hA, fun n => ?_⟩
  have hlo := low n
  calc A ⊔ T.power_2 (n : ℝ) (Λ.pow ι)
      = A ⊔ (T.power_2 ((n + k : ℕ) : ℝ) (T.o.pow ι) ⊔ T.power_2 (n : ℝ) (Λ.pow ι)) := by
        rw [sup_eq_right.mpr hlo]
    _ = (A ⊔ T.power_2 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.power_2 (n : ℝ) (Λ.pow ι) := (sup_assoc _ _ _).symm
    _ = (S (n + k + k) ⊔ T.power_2 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.power_2 (n : ℝ) (Λ.pow ι) := by
        rw [h_a_2 (n + k)]
    _ = S (n + k + k) ⊔ T.power_2 (n : ℝ) (Λ.pow ι) := by
        rw [sup_assoc, sup_eq_right.mpr hlo]
    _ = S n := by
        rw [show n + k + k = n + (k + k) by omega]
        exact (h_witness_52 n (k + k)).symm

theorem tails_tendsto_zero (h : is_unit_sub T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.rel A (T.power_2 (-φ) (Λ.pow ι)) + T.rel (T.power_2 φ (Λ.pow ι)) A) atTop (𝓝 0) := by
  obtain ⟨ψ, -, hb⟩ := unit_sub_witness_nonneg h
  have hg := (T.tails A hA).comp (tendsto_atTop_add_const_right atTop (-ψ) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) ?_
  intro φ
  simp only [Function.comp, id]
  refine add_le_add (ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ A ?_) (ultrafilter_limit_completeness.rel_monotone_left _ ?_ A)
  · have e := shift_inequality_upper (ι := ι) h.1 hb (-φ)
    rwa [show -φ + ψ = -(φ + -ψ) by ring] at e
  · have e := shift_inequality_lower (ι := ι) h.1 hb φ
    rwa [sub_eq_add_neg] at e

end ring_like_structure_on_relation

def _root_.entropy_decomposition_determinant.ring_like_structure_on_relation.make_from_power (T : ring_like_structure_on_relation) (Λ : T.Sub Unit) (h : is_unit_sub T Λ) : ring_like_structure_on_relation :=
  { T with
    o := Λ
    o_in_C_unit := fun ι _ => ring_like_structure_on_relation.pow_mem_lattice h ι
    fin := fun _ hA => ring_like_structure_on_relation.unit_sub_rel_finite h hA
    shift_bound := fun s ι _ hs => ring_like_structure_on_relation.shift_pow_bound_and_rel h s ι hs
    join_shift := fun t φ _ _ _ hS => ring_like_structure_on_relation.translate_join_distributes h t φ hS
    sup_power_mem := fun φ _ _ _ hS => ring_like_structure_on_relation.join_translated_power_in_L h φ hS
    rel_pow_join_formula := fun _ hS _ hS' => ring_like_structure_on_relation.rel_as_sup_of_translates_unit_sub_shifts_and_lattice_isometry h hS hS'
    limit := fun S hL hS => ring_like_structure_on_relation.decomposition_exists_unit_sub_shifts_and_lattice_isometry h S hL hS
    tails := fun _ hA => ring_like_structure_on_relation.tails_tendsto_zero h hA }

namespace ring_like_structure_on_relation

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

@[simp] theorem make_from_power_o_eq (h : is_unit_sub T Λ) : (T.make_from_power Λ h).o = Λ := rfl

@[simp] theorem make_from_power_L_eq (h : is_unit_sub T Λ) : (T.make_from_power Λ h).L ι = T.L ι := rfl

@[simp] theorem make_from_power_C_eq (h : is_unit_sub T Λ) : (T.make_from_power Λ h).C ι = T.C ι := rfl

@[simp] theorem make_from_power_translate_eq (h : is_unit_sub T Λ) (t : ℝ) (S : T.Sub ι) : (T.make_from_power Λ h).power_2 t S = T.power_2 t S := rfl

@[simp] theorem make_from_power_rel_eq (h : is_unit_sub T Λ) (S S' : T.Sub ι) : (T.make_from_power Λ h).rel S S' = T.rel S S' := rfl

theorem measure_pow_scales (U : T.Sub Unit) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (U.pow ι) = Fintype.card ι * T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value U := by
  simp only [admissible_lattice_structure_entropy_decomposition_determinant_3.lub_value, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
  rw [distance_structure_entropy_decomposition_determinant.rel_pow_fintype_eq_card_nsmul, distance_structure_entropy_decomposition_determinant.rel_pow_fintype_eq_card_nsmul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

theorem measure_L_subtracts_power (h : is_unit_sub T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    (T.make_from_power Λ h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value A = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value A - Fintype.card ι * T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value Λ := by
  have h1 := admissible_lattice_structure_entropy_decomposition_determinant_3.height_diff_eq_rel_diff_unfolded (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) ⟨A, hA⟩ ⟨_, pow_mem_lattice h ι⟩
  have h2 := measure_pow_scales (T := T) (ι := ι) Λ
  show (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal = _
  have h_coeff_eq_5 : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value A - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (Λ.pow ι) =
      (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal := h1
  linarith

end ring_like_structure_on_relation

end spectral_character_approximation.matroid_extension
