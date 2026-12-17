module
public import Proofs.reduction_torsion_bound
public import Proofs.nonarchimedean_adic_norms
public import Proofs.weierstrass_curve_j_invariant_2
public import Proofs.weierstrass_valuation_bounds_3

@[expose] public section

namespace valuation_height_bounds_4
namespace elliptic_height_lifting

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def det_two_by_two_elliptic_height_lifting {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem additive_map_smul {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem det_transformed_by_matrix {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    det_two_by_two_elliptic_height_lifting (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * det_two_by_two_elliptic_height_lifting x y * M.det := by
  simp [det_two_by_two_elliptic_height_lifting, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem lifting_additive_map {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem existence_n_s_k (p : ℕ) (hp : p.Prime) (h_pow_le_pow_7 : 20 ≤ p) :
    ∃ n s k, is_admissible_triple_valuation_height_bounds_5 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold is_admissible_triple_valuation_height_bounds_5
  have z_sub_x_ne_zero : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_g3_fixed : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h_g3_fixed with h_g3_fixed | h_g3_fixed
  · rcases z_sub_x_ne_zero with z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases z_sub_x_ne_zero with z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero | z_sub_x_ne_zero
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (valuation_height_diophantine_approximation : WeierstrassCurve K)

private theorem height_at_origin_eq_one (h : minimal_model_condition v valuation_height_diophantine_approximation) : local_height_point v valuation_height_diophantine_approximation 0 = 1 := by
  have : √(v valuation_height_diophantine_approximation.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [local_height_point, this]

private theorem height_bounds_elliptic_height_lifting (h : minimal_model_condition v valuation_height_diophantine_approximation) (P : valuation_height_diophantine_approximation.toAffine.Point) :
    √(v valuation_height_diophantine_approximation.b₈) ≤ local_height_point v valuation_height_diophantine_approximation P ∧ local_height_point v valuation_height_diophantine_approximation P ≤ 1 ∧ 0 < local_height_point v valuation_height_diophantine_approximation P := by
  have z_sub_x_ne_zero : 0 < v valuation_height_diophantine_approximation.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v valuation_height_diophantine_approximation.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr z_sub_x_ne_zero).trans_le (le_max_right _ _)

variable (hL : local_height_addition_formula) (boolean_component_weight : IsNonarchimedean v) (h : minimal_model_condition v valuation_height_diophantine_approximation)
include hL boolean_component_weight h

private theorem height_add_unit_invariant (P Q : valuation_height_diophantine_approximation.toAffine.Point) (hQ : local_height_point v valuation_height_diophantine_approximation Q = 1) :
    local_height_point v valuation_height_diophantine_approximation (P + Q) = local_height_point v valuation_height_diophantine_approximation P := by
  obtain ⟨hs, hs1, hs0⟩ := height_bounds_elliptic_height_lifting v valuation_height_diophantine_approximation h P
  have analyticity_hyp := hL K v valuation_height_diophantine_approximation boolean_component_weight h P Q _ 1 rfl hQ.symm
  have z_sub_x_ne_zero : v valuation_height_diophantine_approximation.b₈ / (local_height_point v valuation_height_diophantine_approximation P * 1) ≤ local_height_point v valuation_height_diophantine_approximation P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left z_sub_x_ne_zero, mul_one] at analyticity_hyp
  have hm : local_height_point v valuation_height_diophantine_approximation (P + Q) ∈
      ({local_height_point v valuation_height_diophantine_approximation (P + Q), local_height_point v valuation_height_diophantine_approximation (P - Q)} : Multiset ℝ) := by simp
  rw [analyticity_hyp] at hm
  simpa using hm

private theorem local_height_pairing_neg_right (Q : valuation_height_diophantine_approximation.toAffine.Point) :
    local_height_point v valuation_height_diophantine_approximation (-Q) = local_height_point v valuation_height_diophantine_approximation Q := by
  obtain ⟨hs, hs1, hs0⟩ := height_bounds_elliptic_height_lifting v valuation_height_diophantine_approximation h Q
  have analyticity_hyp := hL K v valuation_height_diophantine_approximation boolean_component_weight h 0 Q 1 _ (height_at_origin_eq_one v valuation_height_diophantine_approximation h).symm rfl
  have z_sub_x_ne_zero : v valuation_height_diophantine_approximation.b₈ / (1 * local_height_point v valuation_height_diophantine_approximation Q) ≤ 1 * local_height_point v valuation_height_diophantine_approximation Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left z_sub_x_ne_zero, one_mul] at analyticity_hyp
  have hm : local_height_point v valuation_height_diophantine_approximation (0 - Q) ∈
      ({local_height_point v valuation_height_diophantine_approximation (0 + Q), local_height_point v valuation_height_diophantine_approximation (0 - Q)} : Multiset ℝ) := by simp
  rw [analyticity_hyp] at hm
  simpa using hm

private theorem pairing_equal_points_sum_or_diff (P Q : valuation_height_diophantine_approximation.toAffine.Point)
    (hPQ : local_height_point v valuation_height_diophantine_approximation P = local_height_point v valuation_height_diophantine_approximation Q) :
    local_height_point v valuation_height_diophantine_approximation (P + Q) = 1 ∨ local_height_point v valuation_height_diophantine_approximation (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := height_bounds_elliptic_height_lifting v valuation_height_diophantine_approximation h P
  have analyticity_hyp := hL K v valuation_height_diophantine_approximation boolean_component_weight h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at analyticity_hyp
  have hm : (1 : ℝ) ∈ ({1, max (local_height_point v valuation_height_diophantine_approximation P * local_height_point v valuation_height_diophantine_approximation P)
      (v valuation_height_diophantine_approximation.b₈ / (local_height_point v valuation_height_diophantine_approximation P * local_height_point v valuation_height_diophantine_approximation P))} : Multiset ℝ) := by simp
  rw [← analyticity_hyp] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem galois_action_preserves_x_coordinate (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    (galois_action_on_weierstrass_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : weierstrass_points_algebraic_closure W) = 0 from rfl, map_zero]
    simp
  | some h => simp [galois_action_on_weierstrass_points, WeierstrassCurve.Affine.Point.map_some]


private theorem linear_map_scalar_on_zmod {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hf : ∀ a, ∃ c : ZMod p, f a = c • a) : ∃ c : ZMod p, ∀ a, f a = c • a := by
  obtain ⟨c₀, h₀⟩ := hf ![1, 0]
  obtain ⟨c₁, h₁⟩ := hf ![0, 1]
  obtain ⟨c₂, h₂⟩ := hf (![1, 0] + ![0, 1])
  rw [map_add, h₀, h₁] at h₂
  have e₀ := congrFun h₂ 0
  have e₁ := congrFun h₂ 1
  simp at e₀ e₁
  refine ⟨c₀, fun a => ?_⟩
  have ha : a = a 0 • (![1, 0] : Fin 2 → ZMod p) + a 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  rw [ha, map_add, additive_map_smul, additive_map_smul, h₀, h₁, e₀, e₁]
  funext i; fin_cases i <;> simp <;> ring

private theorem bilinear_form_scaled {p : ℕ} (c : ZMod p) (x y : Fin 2 → ZMod p) :
    det_two_by_two_elliptic_height_lifting (c • x) (c • y) = c * c * det_two_by_two_elliptic_height_lifting x y := by
  simp [det_two_by_two_elliptic_height_lifting]; ring

open adic_spectral_norm weierstrass_curve_j_invariant weierstrass_valuation_bounds in
theorem main_result_56 : elliptic_height_lifting := by
  intro hL h_module h_equivariant_perm l_prime_exists h_param_4 log_bounded hMod F _ _ W p K hΔ hp hp_lower_bound hK degree_bound_eq_2 ball_nonzero
  obtain ⟨w, hw, w_nonzero⟩ := degree_bound_eq_2
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_deficiency_pos : 0 < local_deficiency w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold local_deficiency; omega
  have hj : local_deficiency w (j_invariant_variant W) < 0 := by
    have h1 : w.valuation F (j_invariant_variant W) ≠ 0 := fun h => by rw [h] at w_nonzero; exact absurd w_nonzero (by simp)
    have h2 := w_nonzero
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold local_deficiency; omega
  have h_log_le_linear : 0 < finrank F K := Module.finrank_pos
  have h_g_bound_2 : 0 < finrank ℚ F := Module.finrank_pos
  have he := valuation_of_p_bounded_by_finite_rank w p hp
  by_contra hcon
  push Not at hcon
  have phi_vanishes_on_const : (12 : ℤ) * finrank F K * finrank ℚ F < p := by exact_mod_cast hcon
  obtain ⟨v, boolean_component_weight, h_boolean_weight, h_diff_det_hyp⟩ := serre_uniformity_intermediate_field_bound w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with card_def_x
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [card_def_x]; exact_mod_cast this
  have hj0 : j_invariant_variant W ≠ 0 := by
    intro h; rw [h] at hj; simp [local_deficiency] at hj
  have h_j_bound : v (algebraMap F _ (j_invariant_variant W)) = N ^ (-local_deficiency w (j_invariant_variant W)) := h_boolean_weight _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-local_deficiency w (p : F)) := by
    rw [← h_boolean_weight _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have h_j_inv_gt_one : 1 < v (algebraMap F _ (j_invariant_variant W)) := by rw [h_j_bound]; exact one_lt_zpow₀ hN1 (by omega)
  obtain ⟨eisenstein_series_bounds_2, primrec_snd_unpair, r, h_ne_zero_right, hu2, extended_node_to_base, h_eval_ne_zero_9, e, coroot_commutes_with_other_e⟩ := exists_tate_curve_reduced h_module v boolean_component_weight W hΔ h_j_inv_gt_one
  have hoff : ∃ T : weierstrass_points_algebraic_closure eisenstein_series_bounds_2, p • T = 0 ∧
      local_height_point v (eisenstein_series_bounds_2.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have h := valuation_discriminant_bound_weierstrass_valuation_bounds_3 h_equivariant_perm v boolean_component_weight eisenstein_series_bounds_2 h_ne_zero_right extended_node_to_base p (by omega) cubic_diophantine_bound_for_helper_fn
    have h_valuation_eq_6 : v (algebraMap F (AlgebraicClosure F) eisenstein_series_bounds_2.Δ) = N ^ (local_deficiency w (j_invariant_variant W)) := by
      rw [eq_inv_of_mul_eq_one_left h_eval_ne_zero_9, h_j_bound, _root_.zpow_neg, inv_inv]
    rw [hvp, h_valuation_eq_6, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    have h3 : ((p : ℤ) ^ 2 - 1) * (-local_deficiency w (j_invariant_variant W)) ≤ 12 * local_deficiency w (p : F) := by
      by_contra h4
      push Not at h4
      nlinarith
    have h5 : ((p : ℤ) ^ 2 - 1) ≤ ((p : ℤ) ^ 2 - 1) * (-local_deficiency w (j_invariant_variant W)) := by
      have : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
      nlinarith
    have reduction_coordinate_height_dichotomy : (1 : ℤ) ≤ finrank F K := by exact_mod_cast h_log_le_linear
    nlinarith
  obtain ⟨valuation_subring_integral, subring_integral, valuation_subring_integral_2⟩ := hoff
  set valuation_height_diophantine_approximation := eisenstein_series_bounds_2.baseChange (AlgebraicClosure F) with h_int_structure
  have hx : ∀ X : weierstrass_points_algebraic_closure W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ primrec_snd_unpair := by
    intro X hX
    have h := coroot_commutes_with_other_e (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) primrec_snd_unpair ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, local_height_point v valuation_height_diophantine_approximation (e.symm (galois_action_on_weierstrass_points W σ P)) = local_height_point v valuation_height_diophantine_approximation (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have h_witness_42 : galois_action_on_weierstrass_points W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [galois_action_on_weierstrass_points, WeierstrassCurve.Affine.Point.map_some] at h
    have h_x_decomposition : (e.symm (galois_action_on_weierstrass_points W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ h_witness_42, hx _ hP, galois_action_preserves_x_coordinate, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold local_height_point
    rw [h_x_decomposition, hσ]
  obtain ⟨n, s, k, entropy_bound_fn⟩ := existence_n_s_k p hp hp_lower_bound
  obtain ⟨κ, hκ⟩ := h_param_4 n entropy_bound_fn.1
  obtain ⟨ρ, hρ⟩ := log_bounded p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, infimum_related_value, -⟩ := hMod _ _ hc
  obtain ⟨eg, pair_zero_eq_encode_decode_state, ζ, hbg, -, hζ, hact⟩ := l_prime_exists F W p n s k κ ρ ι τ μ hΔ (by omega) entropy_bound_fn hκ hρ infimum_related_value
  have h_rank_bound_4 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  let S : AddSubgroup (Fin 2 → ZMod p) :=
    { carrier := {a | local_height_point v valuation_height_diophantine_approximation (e.symm (eg a)) = 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        rw [height_add_unit_invariant v valuation_height_diophantine_approximation hL boolean_component_weight extended_node_to_base _ _ hb, ha]
      zero_mem' := by simp [height_at_origin_eq_one v valuation_height_diophantine_approximation extended_node_to_base]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        rw [local_height_pairing_neg_right v valuation_height_diophantine_approximation hL boolean_component_weight extended_node_to_base, ha] }
  have image_in_v : ∀ a, a ∈ S ↔ local_height_point v valuation_height_diophantine_approximation (e.symm (eg a)) = 1 := fun a => Iff.rfl
  obtain ⟨a₀, ha₀⟩ := hbg.2 (e valuation_subring_integral) (by rw [← map_nsmul, subring_integral, map_zero])
  have a_zero_not_in_s : a₀ ∉ S := by
    rw [image_in_v, ha₀, e.symm_apply_apply]
    exact valuation_subring_integral_2
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (c : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → c • a ∈ S := by
    intro c a ha
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha m
  have hfix : ∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ := by
    intro σ h_sigma_8 hσ
    obtain ⟨t, g, h_sigma_fixes_zeta, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := lifting_additive_map eg hbg.1 hbg.2 eg (galois_action_on_weierstrass_points W σ)
    have has_deriv_at_smul_single : ∀ a, ∃ c : ZMod p, f a = c • a := by
      intro a
      have hpa : p • eg a = 0 := by
        rw [← map_nsmul]
        have : p • a = 0 := by funext i; simp
        rw [this, map_zero]
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (ball_nonzero σ h_sigma_8 (eg a) hpa)
      refine ⟨(m : ZMod p), hbg.1 ?_⟩
      rw [hf, ← hm, Int.cast_smul_eq_zsmul, map_zsmul]
    obtain ⟨c, hc⟩ := linear_map_scalar_on_zmod f has_deriv_at_smul_single
    have pm_intertwining : (c - 1) • a₀ ∈ S ∨ (c + 1) • a₀ ∈ S := by
      have heq : local_height_point v valuation_height_diophantine_approximation (e.symm (eg (f a₀))) =
          local_height_point v valuation_height_diophantine_approximation (e.symm (eg a₀)) := by
        rw [hf, hinv σ hσ]
      rcases pairing_equal_points_sum_or_diff v valuation_height_diophantine_approximation hL boolean_component_weight extended_node_to_base _ _ heq with h1 | h1
      · right
        rw [image_in_v, add_smul, one_smul, ← hc, map_add, map_add]
        exact h1
      · left
        rw [image_in_v, sub_smul, one_smul, ← hc, map_sub, map_sub]
        exact h1
    have hc1 : c = 1 ∨ c = -1 := by
      rcases pm_intertwining with h | h
      · left
        by_contra h1
        apply a_zero_not_in_s
        have := aeval_homogeneous_scaling_span_integrality_transcendence (c - 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul] at this
      · right
        by_contra h1
        apply a_zero_not_in_s
        have h2 : c + 1 ≠ 0 := fun h3 => h1 (eq_neg_of_add_eq_zero_left h3)
        have := aeval_homogeneous_scaling_span_integrality_transcendence (c + 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    have hfg : ∀ a, f a = ![a 0, t * a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      rw [hf, hg]
    have ht : c * c = t := by
      have h1 := det_transformed_by_matrix t ![1, 0] ![0, 1] g.1
      rw [← hfg, ← hfg, hc, hc, bilinear_form_scaled, Matrix.SpecialLinearGroup.det_coe] at h1
      simpa [det_two_by_two_elliptic_height_lifting] using h1
    have height_eq_one_when_in_ring : t = 1 := by
      rw [← ht]; rcases hc1 with h | h <;> simp [h]
    rw [h_sigma_fixes_zeta, height_eq_one_when_in_ring, ZMod.val_one, pow_one]
  have h1 := h_diff_det_hyp K hK ζ h_rank_bound_4 hζ1 hfix
  have reduction_coordinate_height_dichotomy : (1 : ℤ) ≤ finrank F K := by exact_mod_cast h_log_le_linear
  have h7 : (1 : ℤ) ≤ finrank ℚ F := by exact_mod_cast h_g_bound_2
  nlinarith

end elliptic_height_lifting
end valuation_height_bounds_4
