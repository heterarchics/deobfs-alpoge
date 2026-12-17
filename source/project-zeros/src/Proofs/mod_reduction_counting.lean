module
public import Proofs.modular_gauss_sum_operations
public import Proofs.crt_independence_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

theorem decode_mod_prime_power (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  unfold main_structure_spectral_character_approximation.lift_to_power basis_repr_to_zmod
  change ((((E.w.basis_poly_term 1).repr (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  unfold additive_combinatorics_sieve.Field.lift_vec_to_O
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem degree_bound_from_cubic (E : main_structure_spectral_character_approximation L) (r : ℕ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    r ≤ ⌈E.Z ^ 5⌉₊ - 2 * E.υ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have term_rcuemq : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.beta_T_bounds.1.2.2.2.2.1
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have h_lo_le_one : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (by nlinarith)) term_rcuemq
  have lam_pow_bound : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have hq_inv : (0 : ℝ) < (E.P : ℝ) := by linarith
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have log_five_le_four : (1 : ℝ) ≤ Real.log (E.P : ℝ) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (by norm_num) lam_pow_bound
    linarith
  have bound_monotone_exponent : ((E.P : ℝ)) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.h_pow_le_mul_lo_sq
  have nonvanishing_log_representation : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.log E.sc.lo := by
    have := Real.log_le_log (pow_pos hq_inv _) bound_monotone_exponent
    rw [Real.log_pow, Real.log_mul hq_inv.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hsq : Real.sqrt E.Z ≤ E.Z := by
    have s0 := Real.sqrt_nonneg E.Z
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ E.Z by linarith)
    nlinarith
  have hlo : Real.log E.sc.lo ≤ E.Z := le_trans E.log_bound_sqrt hsq
  have ratio_eq_first_third : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
    by_contra hc
    push Not at hc
    have zero_le_upsilon : (1 : ℝ) ≤ E.υ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 zero_le_upsilon) (sub_nonneg.2 log_five_le_four)]
  have h_last_result : E.Z ≤ E.Z ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < E.Z by linarith) 2]
  have h_inj_2 : 3 * E.Z ^ 3 ≤ E.Z ^ 5 := by
    have h2 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    calc 3 * E.Z ^ 3 = E.Z ^ 3 * 3 := by ring
      _ ≤ E.Z ^ 3 * E.Z ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E.Z ^ 5 := by ring
  have hsum : (r : ℝ) + 2 * E.υ ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := by
    have := Nat.le_ceil (E.Z ^ 5)
    nlinarith
  have h_summable_norm : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hsum
  omega

theorem cardinality_ratio_bound_modular_reduction_counting_independence (κ : ℕ) (E : main_structure_spectral_character_approximation L) (h : E.valid_encoding_structure_conditional_midpoint_protocol (κ + 2)) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  obtain ⟨hc, hZT, -⟩ := h
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have term_dkpmwk : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have term_rcuemq : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.beta_T_bounds.1.2.2.2.2.1
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have beta_in_t : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) term_rcuemq
  have h_lo_le_one : 1 ≤ E.sc.lo := by nlinarith
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    unfold main_structure_spectral_character_approximation.Υ
    push_cast
    exact this
  have upsilon_sq_pos : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have linear_le_tower : E.sc.lo ≤ E.sc.lo ^ 2 := by nlinarith
    have one_le_upsilon_2 : 1 ≤ (E.Υ : ℝ) := by linarith
    have : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    linarith
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.lower_bound_on_M) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have h_le_self_pow_2 : 0 < E.Z ^ κ := pow_pos (by linarith) _
  have reindexed_eq_t : E.sc.T ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have beta_ne_zero : 0 < E.g.β := by linarith
    have : E.g.β⁻¹ * (E.g.β * E.sc.T) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul term_dkpmwk (le_trans beta_in_t upsilon_sq_pos) (by nlinarith) (by linarith [inv_pos.2 beta_ne_zero])
    rwa [← mul_assoc, inv_mul_cancel₀ beta_ne_zero.ne', one_mul] at this
  have h_upsilon_pos : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h_upsilon_pos (by positivity)]
  have h_pow_succ_split : E.Z ^ (κ + 2) = E.Z ^ κ * E.Z * E.Z := by ring
  have : (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z ^ (κ + 2) := by
    rw [h_pow_succ_split]
    have h32 : (32 : ℝ) * E.Z ^ κ ≤ E.Z * E.Z ^ κ := mul_le_mul_of_nonneg_right (by linarith) h_le_self_pow_2.le
    calc (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z * (32 * E.Z ^ κ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ E.Z * (E.Z * E.Z ^ κ) := mul_le_mul_of_nonneg_left h32 (by linarith)
      _ = E.Z ^ κ * E.Z * E.Z := by ring
  linarith

theorem fiberwise_product_preserves_property {ι D Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Δ] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, Γ i → Δ) (hf : ∀ i, uniform_fiber_cardinality (f i)) :
    uniform_fiber_cardinality (fun (a : ∀ i, D → Γ i) (i : ι) (j : D) => f i (a i j)) := by
  classical
  intro c
  let e : {a : ∀ i, D → Γ i // (fun i j => f i (a i j)) = c} ≃ ∀ i (j : D), {g : Γ i // f i g = c i j} :=
    { toFun := fun a i j => ⟨a.1 i j, congrFun (congrFun a.2 i) j⟩
      invFun := fun b => ⟨fun i j => (b i j).1, funext fun i => funext fun j => (b i j).2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun b => funext fun i => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_pi, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hf i (c i j)

def mod_reduction_with_fallback (m q : ℕ) (x : ZMod q) (v : ZMod m) : ZMod m :=
  if x.val < m * (q / m) then ((x.val : ℕ) : ZMod m) else v

theorem mul_div_add_lt {m Q y b : ℕ} (hy : y < m * Q) (hb : b < m) : m * (y / m) + b < m * Q := by
  have h1 : y / m < Q := Nat.div_lt_of_lt_mul hy
  have h2 : m * (y / m + 1) ≤ m * Q := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem product_map_preserves_property_modular_reduction_counting_independence (m q M : ℕ) [NeZero m] [NeZero q] [NeZero M] :
    uniform_fiber_cardinality (fun p : ZMod q × (ZMod m × ZMod M) => (mod_reduction_with_fallback m q p.1 p.2.1, p.2.2)) := by
  classical
  rintro ⟨a, b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : m * (q / m) ≤ q := Nat.mul_div_le q m
  have ha : a.val < m := ZMod.val_lt a
  let e : {p : ZMod q × (ZMod m × ZMod M) // (mod_reduction_with_fallback m q p.1 p.2.1, p.2.2) = (a, b)} ≃ ZMod q :=
    { toFun := fun p => if p.1.1.val < m * (q / m) then ((m * (p.1.1.val / m) + p.1.2.1.val : ℕ) : ZMod q) else p.1.1
      invFun := fun y => if hy : y.val < m * (q / m) then
          ⟨(((m * (y.val / m) + a.val : ℕ) : ZMod q), (((y.val : ℕ) : ZMod m), b)), by
            have hlt := mul_div_add_lt hy ha
            have complex_sign_to_zmod2 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
            simp only [mod_reduction_with_fallback, complex_sign_to_zmod2, hlt, ite_true, Prod.mk.injEq, and_true]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]⟩
        else ⟨(y, (a, b)), by simp [mod_reduction_with_fallback, hy]⟩
      left_inv := by
        rintro ⟨⟨x, v, b'⟩, hp⟩
        simp only [Prod.mk.injEq] at hp
        obtain ⟨hR, rfl⟩ := hp
        by_cases hx : x.val < m * (q / m)
        · have boolean_component_weight : v.val < m := ZMod.val_lt v
          have hlt := mul_div_add_lt hx boolean_component_weight
          have complex_sign_to_zmod2 : ((m * (x.val / m) + v.val : ℕ) : ZMod q).val = m * (x.val / m) + v.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have log_height_division_bound : (m * (x.val / m) + v.val) / m = x.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt boolean_component_weight, add_zero]
          have infimum_related_value : (m * (x.val / m) + v.val) % m = v.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt boolean_component_weight]
          simp only [mod_reduction_with_fallback, hx, ite_true] at hR
          simp only [hx, ite_true, complex_sign_to_zmod2, hlt, dite_true, log_height_division_bound]
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (mul_div_add_lt hx ha) hqm), ← hR,
              ZMod.val_natCast]
            exact Nat.div_add_mod x.val m
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, infimum_related_value]
        · simp only [mod_reduction_with_fallback, hx, ite_false] at hR
          subst hR
          simp [hx]
      right_inv := by
        intro y
        by_cases hy : y.val < m * (q / m)
        · have hlt := mul_div_add_lt hy ha
          have complex_sign_to_zmod2 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have log_height_division_bound : (m * (y.val / m) + a.val) / m = y.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
          simp only [hy, dite_true, complex_sign_to_zmod2, hlt, ite_true, log_height_division_bound]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.div_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]
        · simp [hy] }
  rw [Nat.card_congr e, Nat.card_zmod]
  simp [Fintype.card_prod, ZMod.card]

theorem mod_mismatch_bound {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (m N : ℕ) [NeZero m] [NeZero N] (hmN : m ∣ N) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, product_finite_type → vec_mod_q D (q i)) (hX : uniform_random_variable fun o i => X i o) :
    ∃ weighted_max_norm : ι → product_finite_type → vec_mod_q D N, uniform_random_variable (fun o i => weighted_max_norm i o) ∧
      ∀ i, probability_x (fun o => ∃ j, (((weighted_max_norm i o j).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
        Fintype.card D * m / q i := by
  classical
  obtain ⟨M, rfl⟩ := hmN
  have : NeZero M := ⟨fun h => NeZero.ne (m * M) (by rw [h, mul_zero])⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (ι → D → ZMod m × ZMod M) := ⟨fun _ _ => (0, 0)⟩
  obtain ⟨V, hV, hind⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (ι → D → ZMod m × ZMod M) hX.1
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o i => X i o) V) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hV, hind.symm⟩
  let e : (∀ i, vec_mod_q D (q i)) × (ι → D → ZMod m × ZMod M) ≃ ∀ i, D → ZMod (q i) × (ZMod m × ZMod M) :=
    { toFun := fun p i j => (p.1 i j, p.2 i j)
      invFun := fun b => (fun i j => (b i j).1, fun i j => (b i j).2)
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have extension_defect : uniform_random_variable (fun o => e (shifted_pair (fun o i => X i o) V o)) := independent_family_measure.indep_equiv_map h_lift_preserves_pair e
  have threshold_bound_indexing_construction := extension_defect.comp (fiberwise_product_preserves_property (D := D)
    (fun i (p : ZMod (q i) × (ZMod m × ZMod M)) => (mod_reduction_with_fallback m (q i) p.1 p.2.1, p.2.2))
    (fun i => product_map_preserves_property_modular_reduction_counting_independence m (q i) M))
  let e_map_i_idempotent : (ι → D → ZMod m × ZMod M) ≃ (ι × D → ZMod m) × (ι × D → ZMod M) :=
    { toFun := fun y => (fun k => (y k.1 k.2).1, fun k => (y k.1 k.2).2)
      invFun := fun z i j => (z.1 (i, j), z.2 (i, j))
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have h_cubic := independent_family_measure.indep_equiv_map threshold_bound_indexing_construction e_map_i_idempotent
  obtain ⟨hR, h_prop_3⟩ := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r (D := ι × D) (k := m) (M := M)
    (fun o k => mod_reduction_with_fallback m (q k.1) (X k.1 o k.2) (V o k.1 k.2).1) (fun o k => (V o k.1 k.2).2) h_cubic
  refine ⟨fun i o j => (((mod_reduction_with_fallback m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
    ZMod (m * M)), independent_family_measure.indep_equiv_map hR (Equiv.curry ι D (ZMod (m * M))), fun i => ?_⟩
  have h_inv_ge_one : 0 < q i := Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hsub : probability_x (fun o => ∃ j, (((((mod_reduction_with_fallback m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
      ZMod (m * M)).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
      probability_x (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    obtain ⟨j, hj⟩ := ho
    refine ⟨j, le_of_not_gt fun hlt => hj ?_⟩
    rw [h_prop_3 o (i, j)]
    simp only [mod_reduction_with_fallback, hlt, ite_true]
  have hunion : probability_x (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) ≤
      ∑ j : D, probability_x (fun o => m * (q i / m) ≤ (X i o j).val) := by
    unfold entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x
    have h_set_eq_singleton : {ω : product_finite_type | ∃ j, m * (q i / m) ≤ (X i ω j).val} = ⋃ j, {ω : product_finite_type | m * (q i / m) ≤ (X i ω j).val} := by
      ext ω
      simp
    rw [h_set_eq_singleton]
    exact measureReal_iUnion_fintype_le _
  have h_not_in_ideal_3 : uniform_random_variable (X i) := (indep_pi_iff.1 hX).1 i
  have house_one_le_one_house_function_and_theta_polynomials : ∀ j : D, probability_x (fun o => m * (q i / m) ≤ (X i o j).val) ≤ (m : ℝ) / q i := by
    intro j
    have witt_vector_exists := h_not_in_ideal_3.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : D => ZMod (q i)) j)
      (fun z => ⟨fun _ => z, rfl⟩))
    have hj : probability_x (fun o => m * (q i / m) ≤ (X i o j).val) =
        gl_index_type.probability_x (fun z : ZMod (q i) => m * (q i / m) ≤ z.val) :=
      independent_family_measure.probability_of_preimage witt_vector_exists (fun z : ZMod (q i) => m * (q i / m) ≤ z.val)
    rw [hj]
    unfold gl_index_type.probability_x
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤
        (Finset.Ico (m * (q i / m)) (q i)).card := by
      apply Finset.card_le_card_of_injOn ZMod.val
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hz, ZMod.val_lt z⟩
      · exact (ZMod.val_injective _).injOn
    rw [Nat.card_Ico] at hc
    have h1 := Nat.mod_add_div (q i) m
    have h2 := Nat.mod_lt (q i) hm
    have h3 : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤ m := by omega
    convert (Nat.cast_le (α := ℝ)).2 h3 using 3
    ext z
    simp
  calc _ ≤ _ := hsub
    _ ≤ _ := hunion
    _ ≤ ∑ _j : D, (m : ℝ) / q i := Finset.sum_le_sum fun j _ => house_one_le_one_house_function_and_theta_polynomials j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem exists_power_r_divisors : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q q' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) → E.family_independence X →
      E.family_independence W →
      ∃ (weighted_max_norm : ι → product_finite_type → vec_mod_q E.w.D (energy_power_bound E 2)) (D : ι → product_finite_type → vec_mod_q E.w.D (energy_power_bound E 3))
        (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
        E.family_independence weighted_max_norm ∧ (∀ i, probability_x (fun ω => E.lift_to_power r (weighted_max_norm i) ω ≠ E.lift_to_power r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) ∧
        E.family_independence D ∧ uniform_random_variable (fun ω => ((fun i => weighted_max_norm i ω), (fun i => D i ω))) ∧
        uniform_random_variable (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        uniform_random_variable (fun ω => ((fun i => weighted_max_norm i ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
        entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun ω => ((fun i => weighted_max_norm i ω), (fun i => W i ω))) (fun ω i => D i ω) := by
  intro κ
  refine ⟨κ + 2, fun E hE ι _ _ r q q' _ _ X W _ hr hq hX hW => ?_⟩
  have h_t_2 : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ energy_power_bound E 2 := pow_dvd_pow _ (degree_bound_from_cubic E r hr)
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have h_upsilon_nonneg : 0 < E.Υ ^ 2 := by
    show 0 < (E.P ^ E.υ) ^ 2
    exact pow_pos (pow_pos hP0 _) 2
  obtain ⟨weighted_max_norm, h_nonvanishing_result, h_sum_le_tower⟩ := mod_mismatch_bound (E.P ^ r) (energy_power_bound E 2) hdvd q X hX
  obtain ⟨full_sum_bounds_and_degree_inequality, hI1⟩ := h_nonvanishing_result.1
  obtain ⟨doubled_fin, hI2⟩ := hW.1
  have h_lift_preserves_pair : DependsOn (fun ω => ((fun i => weighted_max_norm i ω), (fun i => W i ω))) ((full_sum_bounds_and_degree_inequality ∪ doubled_fin : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    fun x y h => Prod.ext (hI1 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
      (hI2 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))
  have h_deriv_continuous : DependsOn (fun ω i => weighted_max_norm i ω) ((full_sum_bounds_and_degree_inequality ∪ doubled_fin : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    fun x y h => congrArg Prod.fst (h_lift_preserves_pair h)
  obtain ⟨d_h_eq_zero, J, hIJ, h_divisor_exists, h_j_bound_3⟩ :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.exists_power_r_divisors ((ι → vec_mod_q E.w.D (energy_power_bound E 3)) × (ι → vec_mod_q E.w.D (E.complement_power r))) (full_sum_bounds_and_degree_inequality ∪ doubled_fin)
  have h_depends_on_2 : DependsOn d_h_eq_zero (J : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_j_bound_3
  have h_norm_bound_18 : DependsOn (fun ω i => (d_h_eq_zero ω).1 i) (J : Set pair_index_type_entropy_decomposition_determinant) := fun x y h => congrArg Prod.fst (h_depends_on_2 h)
  have h_analytic : uniform_random_variable (shifted_pair (fun ω i => (d_h_eq_zero ω).1 i) (fun ω i => (d_h_eq_zero ω).2 i)) := h_divisor_exists
  have h_dual_deriv_2 : uniform_random_variable (fun ω i => (d_h_eq_zero ω).1 i) := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_analytic).1
  refine ⟨weighted_max_norm, fun i ω => (d_h_eq_zero ω).1 i, fun i ω => (d_h_eq_zero ω).2 i, h_nonvanishing_result, fun i => ?_, h_dual_deriv_2,
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_nonvanishing_result, h_dual_deriv_2, indep_of_disjoint_index_sets h_deriv_continuous h_norm_bound_18 hIJ⟩, h_analytic,
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_nonvanishing_result, h_analytic, indep_of_disjoint_index_sets h_deriv_continuous h_depends_on_2 hIJ⟩, indep_of_disjoint_index_sets h_lift_preserves_pair h_norm_bound_18 hIJ⟩
  have hsub : probability_x (fun ω => E.lift_to_power r (weighted_max_norm i) ω ≠ E.lift_to_power r (X i) ω) ≤
      probability_x (fun o => ∃ j, (((weighted_max_norm i o j).val : ℕ) : ZMod (E.P ^ r)) ≠ (((X i o j).val : ℕ) : ZMod (E.P ^ r))) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    by_contra hn
    push Not at hn
    exact ho (funext fun j => by rw [decode_mod_prime_power, decode_mod_prime_power]; exact hn j)
  have h_inv_ge_one : (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast hq i
  have pos_power_term : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have h_upsilon_pos : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_upsilon_nonneg
  have log_height_division_bound : (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ pos_power_term h_upsilon_pos]
    push_cast
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_inv_ge_one moller_character_formula]
  calc _ ≤ _ := hsub
    _ ≤ _ := h_sum_le_tower i
    _ ≤ _ := log_height_division_bound
    _ ≤ _ := cardinality_ratio_bound_modular_reduction_counting_independence κ E hE

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
