module

public import Proofs.spectral_approximation_main
public import Proofs.modular_measure_approximation
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace spectral_character_approximation.main_structure_spectral_character_approximation.modular_surjectivity_and_box_reduction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem measure_union_bound_zmod_surjection_bounds {κ : Type} (s : Finset κ) (A : κ → product_finite_type → Prop) :
    probability_x (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, probability_x (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (modular_update_probability.prob_of_false fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (modular_update_probability.measure_subadditivity_union (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

def zmod_truncation (k q : ℕ) (x : ZMod q) (u : ZMod k) : ZMod k :=
  if x.val < q / k * k then ((x.val : ℤ) : ZMod k) else u

theorem zmod_counting_identity (m : ℕ) (c : ZMod (m + 1)) (a : ℕ) :
    (∑ i ∈ Finset.range (a * (m + 1)), if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0) = a := by
  classical
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    have h : ∀ i : ℕ, (((a * (m + 1) + i : ℕ) : ZMod (m + 1))) = (i : ZMod (m + 1)) := by
      intro i
      have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by
        rw [← Nat.cast_succ]
        exact ZMod.natCast_self _
      push_cast
      rw [h0, mul_zero, zero_add]
    refine (Finset.sum_congr rfl fun x _ => if_congr (Q := ((x : ℕ) : ZMod (m + 1)) = c)
      ⟨fun e => (h x).symm.trans e, fun e => (h x).trans e⟩ rfl rfl).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0)]
    refine (Finset.sum_congr rfl fun (x : Fin (m + 1)) _ => if_congr (Q := @Eq (ZMod (m + 1)) x c)
      ⟨fun e => (ZMod.natCast_zmod_val (n := m + 1) x).symm.trans e,
        fun e => (ZMod.natCast_zmod_val (n := m + 1) x).trans e⟩ rfl rfl).trans ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_eq_one.2 ⟨c, by ext y; simp; exact Finset.mem_singleton.symm⟩

theorem product_map_surjective_zmod_surjection_bounds (k q : ℕ) [NeZero k] [NeZero q] (hk : k ≤ q) :
    uniform_fiber_cardinality (fun z : ZMod q × ZMod k => zmod_truncation k q z.1 z.2) := by
  classical
  intro c
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hx : ∀ x : ZMod (n + 1), (∑ u : ZMod (m + 1), if zmod_truncation (m + 1) (n + 1) x u = c then 1 else 0) =
      if x.val < (n + 1) / (m + 1) * (m + 1) then (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0)
      else 1 := by
    intro x
    unfold zmod_truncation
    by_cases h1 : x.val < (n + 1) / (m + 1) * (m + 1)
    · simp only [h1, ite_true, Int.cast_natCast]
      by_cases h2 : ((x.val : ℕ) : ZMod (m + 1)) = c
      · simp [h2]
      · simp only [h2, ite_false, Finset.sum_const_zero]
    · simp only [h1, ite_false]
      exact Finset.sum_ite_eq' Finset.univ c (fun _ => 1) |>.trans (by simp)
  rw [Finset.sum_congr rfl fun x _ => hx x]
  rw [show (∑ x : ZMod (n + 1), if x.val < (n + 1) / (m + 1) * (m + 1) then
      (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) =
      ∑ i ∈ Finset.range (n + 1), if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1 from
    Fin.sum_univ_eq_sum_range (fun i => if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) (n + 1)]
  set a := (n + 1) / (m + 1)
  have ha : a * (m + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
  rw [← Finset.sum_range_add_sum_Ico _ ha]
  have e1 : (∑ i ∈ Finset.range (a * (m + 1)), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = (m + 1) * a := by
    conv_rhs => rw [← zmod_counting_identity m c a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left_iff.2 fun hn => absurd (Finset.mem_range.1 hi) hn]
    split_ifs <;> simp
  have e2 : (∑ i ∈ Finset.Ico (a * (m + 1)) (n + 1), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = n + 1 - a * (m + 1) := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1))]
    simp
  rw [e1, e2]
  rw [Nat.mul_comm]
  omega

theorem pi_map_surjective {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → Type} [∀ s, Fintype (A s)]
    [∀ s, Fintype (B s)] (f : ∀ s, A s → B s) (hf : ∀ s, uniform_fiber_cardinality (f s)) :
    uniform_fiber_cardinality (fun (x : ∀ s, A s) s => f s (x s)) := by
  intro c
  have e : {x : ∀ s, A s // (fun s => f s (x s)) = c} ≃ ∀ s, {a // f s a = c s} :=
    (Equiv.subtypeEquivRight fun x => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun s a => f s a = c s))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => hf s (c s)

theorem non_divisible_elements_bound (k q : ℕ) [NeZero k] [NeZero q] :
    (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ k := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ (Finset.Ico (q / k * k) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Nat.le_of_not_lt hx, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at h1
  have h2 := Nat.div_add_mod q k
  have h3 := Nat.mod_lt q hk
  have h4 : q / k * k = k * (q / k) := Nat.mul_comm _ _
  omega

theorem surjective_prod_map_surjective {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} (hf : uniform_fiber_cardinality f) :
    uniform_fiber_cardinality (fun z : A × C => (f z.1, z.2)) := by
  intro c
  have e : {z : A × C // (f z.1, z.2) = c} ≃ {a // f a = c.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Prod.fst z.2⟩
      invFun := fun a => ⟨(a.1, c.2), Prod.ext a.2 rfl⟩
      left_inv := fun z => by
        obtain ⟨⟨a, b⟩, h⟩ := z
        obtain rfl : b = c.2 := congrArg Prod.snd h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf c.1]

theorem reduce_box_modulus_with_error_bound {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : Type} [Fintype Γ] (k : ℕ) [NeZero k] (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q D (q i))
    (V : product_finite_type → Γ) (hk : ∀ i, k ≤ q i) (hX : uniform_random_variable (fun o => ((fun i => X i o), V o))) :
    ∃ Ê : ι → product_finite_type → vec_mod_q D k, uniform_random_variable (fun o => ((fun i => Ê i o), V o)) ∧
      ∀ i, probability_x (fun o => Ê i o ≠ fun j => (((X i o j).val : ℤ) : ZMod k)) ≤ Fintype.card D * (k : ℝ) / q i := by
  classical
  obtain ⟨F, hF, subfield_gen_le⟩ := exists_independent_rename (ι → D → ZMod k) (Z := fun o => ((fun i => X i o), V o)) hX.1
  have hP : uniform_random_variable (shifted_pair (fun o => ((fun i => X i o), V o)) F) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hF, subfield_gen_le.symm⟩
  let e : ((∀ i, vec_mod_q D (q i)) × Γ) × (ι → D → ZMod k) ≃ (∀ p : ι × D, ZMod (q p.1) × ZMod k) × Γ :=
    { toFun := fun z => (fun p => (z.1.1 p.1 p.2, z.2 p.1 p.2), z.1.2)
      invFun := fun y => ((fun i j => (y.1 (i, j)).1, y.2), fun i j => (y.1 (i, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := independent_family_measure.indep_equiv_map hP e
  have h2 := uniform_random_variable.comp h1 (surjective_prod_map_surjective (C := Γ)
    (pi_map_surjective (fun (p : ι × D) (z : ZMod (q p.1) × ZMod k) => zmod_truncation k (q p.1) z.1 z.2)
      fun (p : ι × D) => product_map_surjective_zmod_surjection_bounds k (q p.1) (hk p.1)))
  have h3 := independent_family_measure.indep_equiv_map h2 (Equiv.prodCongr (Equiv.curry ι D (ZMod k)) (Equiv.refl Γ))
  refine ⟨fun i o j => zmod_truncation k (q i) (X i o j) (F o i j), h3, fun i => ?_⟩
  have hsub : ∀ o, (fun j => zmod_truncation k (q i) (X i o j) (F o i j)) ≠ (fun j => (((X i o j).val : ℤ) : ZMod k)) →
      ∃ j ∈ (Finset.univ : Finset D), ¬ (X i o j).val < q i / k * k := by
    intro o h
    by_contra hn
    push Not at hn
    exact h (funext fun j => by simp [zmod_truncation, hn j (Finset.mem_univ j)])
  refine (modular_update_probability.entropy_monotone_in_event hsub).trans ((measure_union_bound_zmod_surjection_bounds _ _).trans ?_)
  have h_log_height_nonneg_4 : uniform_random_variable (fun o i => X i o) := independent_family_measure.indep_fst (E' := V) hX
  have hj : ∀ j, probability_x (fun o => ¬ (X i o j).val < q i / k * k) ≤ (k : ℝ) / q i := by
    intro j
    let g : (∀ i, vec_mod_q D (q i)) →+ ZMod (q i) := (Pi.evalAddMonoidHom (fun _ => ZMod (q i)) j).comp
      (Pi.evalAddMonoidHom (fun i => vec_mod_q D (q i)) i)
    have hg : Function.Surjective g := fun z => ⟨Pi.single i (Pi.single j z), by simp [g]⟩
    have hu : uniform_random_variable (fun o => X i o j) := uniform_random_variable.comp h_log_height_nonneg_4 (surjective_add_hom_is_measurable g hg)
    rw [independent_family_measure.probability_of_preimage hu (fun x : ZMod (q i) => ¬ x.val < q i / k * k)]
    unfold gl_index_type.probability_x
    rw [ZMod.card]
    gcongr
    have := non_divisible_elements_bound k (q i)
    convert this
  calc ∑ j ∈ (Finset.univ : Finset D), probability_x (fun o => ¬ (X i o j).val < q i / k * k)
      ≤ ∑ _j ∈ (Finset.univ : Finset D), (k : ℝ) / q i := Finset.sum_le_sum fun j _ => hj j
    _ = Fintype.card D * (k : ℝ) / q i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end spectral_character_approximation.main_structure_spectral_character_approximation.modular_surjectivity_and_box_reduction

namespace spectral_character_approximation.main_structure_spectral_character_approximation.modular_surjectivity_and_box_reduction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem val_cast_zmod (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, basis_repr_rounding]

theorem Z_le_T_when_degree_at_least_two (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 2) : E.Z ≤ E.sc.T :=
  (le_self_pow₀ (le_trans (by norm_num) E.lower_bound_z) (by norm_num)).trans hE.2.1

theorem card_D_bound_by_tau_times_upsilon (E : main_structure_spectral_character_approximation L) (hcR : 2 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hW := E.beta_T_bounds.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) hW.2.2.1
  have beta_in_t : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have h_beta_sq_le_lo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ beta_in_t hcR).trans hW.2.2.2.1
  have h_lo_le_one : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ beta_in_t) h_beta_sq_le_lo
  have h_sc_lo_sq : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]; exact E.sc_lo_sq_bound
  have lo_le_upsilon : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_lo_le_one (by norm_num)).trans h_sc_lo_sq
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.lower_bound_on_M) _
    exact_mod_cast (h1.le.trans h2)
  have h_moller : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_tau_fixed_2 : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have beta_ne_zero : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_tau_fixed_2 (h_beta_sq_le_lo.trans lo_le_upsilon) (by positivity) E.sc.tau_positive_2.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.sc_T_lower_bound]) (by linarith)
  linarith

theorem card_D_ratio_bound (E : main_structure_spectral_character_approximation L) (hd : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ) {r q : ℕ}
    (hq : E.P ^ r * E.Υ ^ 2 ≤ q) : Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have one_le_upsilon_2 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hP0 : 0 < E.P := lt_of_lt_of_le (by norm_num) E.lower_bound_on_M
  have h_t_2 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hP0 r
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have zero_character_bounded_denominator : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_t_2 (by positivity)) hq'
  have g_nonzero_tau : 0 ≤ E.sc.τ := E.sc.tau_positive_2.le
  have ups_le_ups_sq : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ one_le_upsilon_2 (by norm_num)
  have a1 := mul_le_mul_of_nonneg_right hd h_t_2.le
  have a2 := mul_le_mul_of_nonneg_left hq' g_nonzero_tau
  rw [div_le_iff₀ zero_character_bounded_denominator]
  nlinarith [mul_nonneg (mul_nonneg g_nonzero_tau h_t_2.le) (sub_nonneg.2 ups_le_ups_sq)]

end spectral_character_approximation.main_structure_spectral_character_approximation.modular_surjectivity_and_box_reduction

namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduce_family_of_boxes_modulus_with_error : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Fintype Γ] (r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (Y : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (V : product_finite_type → Γ),
      uniform_random_variable (fun o => ((fun i => Y i o), V o)) → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      ∃ Ê : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ r), uniform_random_variable (fun o => ((fun i => Ê i o), V o)) ∧
        ∀ i, probability_x (fun o => Ê i o ≠ E.lift_to_power r (Y i) o) ≤ E.sc.τ / 32 := by
  refine ⟨2, fun E hE ι _ _ Γ _ r q _ Y V hU hq => ?_⟩
  have hd := modular_surjectivity_and_box_reduction.card_D_bound_by_tau_times_upsilon E hE.1 (modular_surjectivity_and_box_reduction.Z_le_T_when_degree_at_least_two E hE)
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) (hq i)
  obtain ⟨Ê, h_box_reduction, h_approx_bound_11⟩ := modular_surjectivity_and_box_reduction.reduce_box_modulus_with_error_bound (E.P ^ r) q Y V hk hU
  refine ⟨Ê, h_box_reduction, fun i => ?_⟩
  have h1 : ∀ o, E.lift_to_power r (Y i) o = fun j => (((Y i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (modular_surjectivity_and_box_reduction.val_cast_zmod E r (Y i) o)
  simp only [h1]
  exact (h_approx_bound_11 i).trans (modular_surjectivity_and_box_reduction.card_D_ratio_bound E hd (hq i))

theorem reduce_single_box_modulus_with_error : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {Γ : Type} [Fintype Γ] (r q' : ℕ) [NeZero q'] (Y : product_finite_type → vec_mod_q E.w.D q') (V : product_finite_type → Γ),
      uniform_random_variable (fun o => (Y o, V o)) → E.P ^ r * E.Υ ^ 2 ≤ q' →
      ∃ Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r), uniform_random_variable (fun o => (Ê o, V o)) ∧
        probability_x (fun o => Ê o ≠ E.lift_to_power r Y o) ≤ E.sc.τ / 32 := by
  obtain ⟨c, hc⟩ := reduce_family_of_boxes_modulus_with_error (L := L)
  refine ⟨c, fun E hE Γ _ r q' _ Y V hU hq => ?_⟩
  let e : vec_mod_q E.w.D q' × Γ ≃ (Unit → vec_mod_q E.w.D q') × Γ :=
    { toFun := fun z => (fun _ => z.1, z.2)
      invFun := fun y => (y.1 (), y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Ê, h_box_reduction, h_approx_bound_11⟩ := @hc E hE Unit _ _ Γ _ r (fun _ => q') (fun _ => inferInstance) (fun _ => Y) V
    (independent_family_measure.indep_equiv_map hU e) (fun _ => hq)
  let e' : (Unit → vec_mod_q E.w.D (E.P ^ r)) × Γ ≃ vec_mod_q E.w.D (E.P ^ r) × Γ :=
    { toFun := fun y => (y.1 (), y.2)
      invFun := fun z => (fun _ => z.1, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Ê (), independent_family_measure.indep_equiv_map h_box_reduction e', h_approx_bound_11 ()⟩

theorem reduce_sum_of_boxes_modulus_with_error : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (r q q₁ : ℕ) [NeZero q] [NeZero q₁] (X : product_finite_type → vec_mod_q E.w.D q) (Y : product_finite_type → vec_mod_q E.w.D q₁),
      uniform_random_variable (fun o => (X o, Y o)) → q₁ * E.Υ ≤ q →
      probability_x (fun o => E.w.twisted_module_map 1 (E.add_mod_q X Y) o ≠ E.w.twisted_module_map 1 X o + E.w.twisted_module_map 1 Y o) ≤ E.sc.τ / 32 ∧
        probability_x (fun o => E.lift_to_power r (E.add_mod_q X Y) o ≠ E.lift_to_power r X o + E.lift_to_power r Y o) ≤ E.sc.τ / 32 := by
  classical
  refine ⟨2, fun E hE r q q₁ _ _ X Y hU hq => ?_⟩
  have hd := modular_surjectivity_and_box_reduction.card_D_bound_by_tau_times_upsilon E hE.1 (modular_surjectivity_and_box_reduction.Z_le_T_when_degree_at_least_two E hE)
  have hX : uniform_random_variable X := independent_family_measure.indep_fst (E := X) (E' := Y) hU
  have integral_valued_implies_bounded_denominator : q₁ ≤ q := le_trans (Nat.le_mul_of_pos_right q₁ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) hq
  have boolean_component_weight : ∀ o, ¬ (∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) →
      ∀ j, (E.add_mod_q X Y o j).val = (X o j).val + (Y o j).val := by
    intro o hn j
    have h1 : (X o j).val < q - q₁ := by
      by_contra h
      exact hn ⟨j, Finset.mem_univ j, Nat.le_of_not_lt h⟩
    have h2 := ZMod.val_lt (Y o j)
    simp only [main_structure_spectral_character_approximation.add_mod_q]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (Y o j).val < q),
      Nat.mod_eq_of_lt (by omega)]
  have hW : probability_x (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) ≤ E.sc.τ / 32 := by
    refine (modular_surjectivity_and_box_reduction.measure_union_bound_zmod_surjection_bounds _ _).trans ?_
    have hj : ∀ j, probability_x (fun o => q - q₁ ≤ (X o j).val) ≤ (q₁ : ℝ) / q := by
      intro j
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod q) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have witt_vector_exists : uniform_random_variable (fun o => X o j) := by
        have := uniform_random_variable.comp hX (surjective_add_hom_is_measurable _ hs)
        convert this using 1
        funext o
        rfl
      have := additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure witt_vector_exists (q - q₁)
      rwa [Nat.sub_sub_self integral_valued_implies_bounded_denominator] at this
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_eq_q : (q₁ : ℝ) * E.Υ ≤ q := by exact_mod_cast hq
    calc ∑ j ∈ (Finset.univ : Finset E.w.D), probability_x (fun o => q - q₁ ≤ (X o j).val)
        ≤ ∑ _j ∈ (Finset.univ : Finset E.w.D), (q₁ : ℝ) / q := Finset.sum_le_sum fun j _ => hj j
      _ = Fintype.card E.w.D * (q₁ : ℝ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ E.sc.τ / 32 := by
        rw [div_le_iff₀ zero_character_bounded_denominator]
        have a1 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q₁ : (0 : ℝ) ≤ q₁)
        have a2 := mul_le_mul_of_nonneg_left h_eq_q E.sc.tau_positive_2.le
        nlinarith
  constructor
  · refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, boolean_component_weight o hn, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  · refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    funext j
    simp only [Pi.add_apply, modular_surjectivity_and_box_reduction.val_cast_zmod, boolean_component_weight o hn j, Nat.cast_add, Int.cast_add]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
