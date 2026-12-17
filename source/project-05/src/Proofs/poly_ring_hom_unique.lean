module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace ring_hom_extension_valuation

def map_closed_sub (K : Type) [CommRing K] [Algebra ℚ K] : lie_adjoint_and_bilinear_forms →+* K[X][X] :=
  mapRingHom (mapRingHom (algebraMap ℚ K))

@[simp] theorem poly_ring_hom_maps_CX (K : Type) [CommRing K] [Algebra ℚ K] : map_closed_sub K (C X) = C X := by
  simp [map_closed_sub]

@[simp] theorem poly_ring_hom_maps_X (K : Type) [CommRing K] [Algebra ℚ K] : map_closed_sub K X = X := by
  simp [map_closed_sub]

theorem poly_ring_hom_unique {A : Type*} [Semiring A] {u v : lie_adjoint_and_bilinear_forms →+* A} (h₁ : u (C X) = v (C X))
    (h₂ : u X = v X) : u = v := by
  have hC : u.comp C = v.comp C :=
    Polynomial.ringHom_ext (fun a => RingHom.congr_fun
      (RingHom.ext_rat ((u.comp C).comp C) ((v.comp C).comp C)) a) h₁
  exact Polynomial.ringHom_ext (fun p => RingHom.congr_fun hC p) h₂

theorem aeval_eval_eq_ring_hom {K A : Type} [Field K] [Algebra ℚ K] [CommRing A] [Algebra K A]
    (w : lie_adjoint_and_bilinear_forms →+* A) (a b : A) (ha : w (C X) = a) (hb : w X = b) (g : lie_adjoint_and_bilinear_forms) :
    aevalAeval a b (map_closed_sub K g) = w g :=
  RingHom.congr_fun (poly_ring_hom_unique (u := (aevalAeval a b : K[X][X] →ₐ[K] A).toRingHom.comp (map_closed_sub K))
    (v := w) (by simp [ha]) (by simp [hb])) g

theorem eval_eq_ring_hom {K : Type} [CommRing K] [Algebra ℚ K] (w : lie_adjoint_and_bilinear_forms →+* K) (a b : K)
    (ha : w (C X) = a) (hb : w X = b) (g : lie_adjoint_and_bilinear_forms) : (map_closed_sub K g).evalEval a b = w g :=
  RingHom.congr_fun (poly_ring_hom_unique (u := (evalEvalRingHom a b).comp (map_closed_sub K)) (v := w)
    (by simp [ha]) (by simp [hb])) g

theorem alg_closed_algebraic_implies_in_field {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω}
    (hz : IsAlgebraic K z) : z ∈ O := by
  obtain ⟨p, hm, hp⟩ := hz.isIntegral
  let g : K →+* O := (algebraMap K Ω).codRestrict O hO
  have hg : (algebraMap O Ω).comp g = algebraMap K Ω := RingHom.ext fun _ => rfl
  have hint : IsIntegral O z := ⟨p.map g, hm.map g, by rw [eval₂_map, hg]; exact hp⟩
  have boolean_component_weight : O.valuation.Integers O :=
    ⟨Subtype.val_injective, fun x => (O.valuation_le_one_iff x).2 x.2,
      fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).1 h⟩, rfl⟩⟩
  exact (O.valuation_le_one_iff z).1 (boolean_component_weight.mem_of_integral hint)

theorem derivation_module_independence {K : Type} [Field K] [CharZero K] (m m' : Module ℚ K)
    (D : @Derivation ℚ K K _ _ _ _ _ m) :
    ∃ D' : @Derivation ℚ K K _ _ _ _ _ m', ∀ z, D' z = D z := by
  obtain rfl : m = m' := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

theorem taylor_series_of_derivative_one {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {x : K} (hx : D x = 1) : τ x = PowerSeries.C x + PowerSeries.X := by
  ext m
  rw [hτ]
  rcases m with _ | _ | m
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, hx, Function.iterate_succ_apply, D.map_one_eq_zero,
      Function.iterate_fixed (map_zero D)]
    simp [PowerSeries.coeff_X]

theorem taylor_series_of_kernel_element {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {t : K} (ht : D t = 0) : τ t = PowerSeries.C t := by
  ext m
  rw [hτ]
  rcases m with _ | m
  · simp
  · rw [Function.iterate_succ_apply, ht, Function.iterate_fixed (map_zero D)]
    simp

theorem nonzero_poly_has_nonzero_eval_ring_hom_extension_valuation {g : lie_adjoint_and_bilinear_forms} (hg : g ≠ 0) : ∃ a b : ℚ, g.evalEval a b ≠ 0 := by
  by_contra! h
  apply hg
  ext m : 1
  apply Polynomial.funext
  intro a
  have h0 : g.map (evalRingHom a) = 0 := Polynomial.funext fun b => by
    rw [map_evalRingHom_eval, h, eval_zero]
  have := congrArg (fun p => p.coeff m) h0
  simpa [coeff_map] using this

theorem common_denominator_existence_ring_hom_extension_valuation (x' y' : E) :
    ∃ p q r : lie_adjoint_and_bilinear_forms, r ≠ 0 ∧ ι p = x' * ι r ∧ ι q = y' * ι r := by
  obtain ⟨p₁, r₁, hr₁, rfl⟩ := IsFractionRing.div_surjective (A := lie_adjoint_and_bilinear_forms) x'
  obtain ⟨q₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := lie_adjoint_and_bilinear_forms) y'
  have h₁ : algebraMap lie_adjoint_and_bilinear_forms E r₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₁
  have h₂ : algebraMap lie_adjoint_and_bilinear_forms E r₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₂
  refine ⟨p₁ * r₂, q₁ * r₁, r₁ * r₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hr₁) (nonZeroDivisors.ne_zero hr₂), ?_, ?_⟩ <;>
  · simp only [ι, map_mul]
    field_simp

theorem nonstandard_eval_not_injective (f : lie_adjoint_and_bilinear_forms) {x' y' : E} (h : (map_closed_sub E f).evalEval x' y' = ι f)
    (kernel_nonzero : (x', y') ≠ (ι (C X), ι X)) : ¬ Function.Injective (ev f) := by
  obtain ⟨p, q, r, hr, hp, hq⟩ := common_denominator_existence_ring_hom_extension_valuation x' y'
  have h_retraction : ι r ≠ 0 := fun h0 => hr (IsFractionRing.injective lie_adjoint_and_bilinear_forms E (h0.trans (map_zero _).symm))
  have homogeneous_component_preserved_under_move : r * (p - C X * r) ≠ 0 ∨ r * (q - X * r) ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨h₁, h₂⟩
    rw [mul_eq_zero, sub_eq_zero] at h₁ h₂
    apply kernel_nonzero
    have e₁ : x' = ι (C X) := by
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ hr
      · apply mul_right_cancel₀ h_retraction
        rw [← hp, h₁]
        simp [ι]
    have e₂ : y' = ι X := by
      rcases h₂ with h₂ | h₂
      · exact absurd h₂ hr
      · apply mul_right_cancel₀ h_retraction
        rw [← hq, h₂]
        simp [ι]
    rw [e₁, e₂]
  obtain ⟨a, b, hra, hab⟩ : ∃ a b : ℚ, r.evalEval a b ≠ 0 ∧
      ((p - C X * r).evalEval a b ≠ 0 ∨ (q - X * r).evalEval a b ≠ 0) := by
    rcases homogeneous_component_preserved_under_move with h0 | h0
    · obtain ⟨a, b, h1⟩ := nonzero_poly_has_nonzero_eval_ring_hom_extension_valuation h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inl h1.2⟩
    · obtain ⟨a, b, h1⟩ := nonzero_poly_has_nonzero_eval_ring_hom_extension_valuation h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inr h1.2⟩
  let M : Submonoid lie_adjoint_and_bilinear_forms := Submonoid.powers r
  let L := Localization M
  have h_injective_8 : Function.Injective (algebraMap lie_adjoint_and_bilinear_forms L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have h_witt_in_filter : ∀ s : M, IsUnit (algebraMap lie_adjoint_and_bilinear_forms E s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ h_retraction).pow m
  have h_last_hyp : ∀ s : M, IsUnit (evalEvalRingHom a b s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hra).pow m
  let ψ : L →+* E := IsLocalization.lift (M := M) (S := L) h_witt_in_filter
  let σ : L →+* ℚ := IsLocalization.lift (M := M) (S := L) h_last_hyp
  have h_injective_14 : Function.Injective ψ :=
    (IsLocalization.lift_injective_iff h_witt_in_filter).2 fun u v =>
      h_injective_8.eq_iff.trans (IsFractionRing.injective lie_adjoint_and_bilinear_forms E).eq_iff.symm
  let X' : L := IsLocalization.mk' L p (⟨r, Submonoid.mem_powers r⟩ : M)
  let Y' : L := IsLocalization.mk' L q (⟨r, Submonoid.mem_powers r⟩ : M)
  have h_embed_prop : ψ X' = x' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hp)
  have psi_root_eq_yb : ψ Y' = y' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hq)
  have h_inverse_ext : σ X' = p.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have sigma_y_prime_eq : σ Y' = q.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hL : (map_closed_sub L f).evalEval X' Y' = algebraMap lie_adjoint_and_bilinear_forms L f := by
    apply h_injective_14
    have h1 := eval_eq_ring_hom (K := E) (ψ.comp ((evalEvalRingHom X' Y').comp (map_closed_sub L))) x' y'
      (by simp [h_embed_prop]) (by simp [psi_root_eq_yb]) f
    rw [IsLocalization.lift_eq]
    exact h1.symm.trans h
  have h1 : f.evalEval (σ X') (σ Y') = σ ((map_closed_sub L f).evalEval X' Y') :=
    RingHom.congr_fun (poly_ring_hom_unique (u := evalEvalRingHom (σ X') (σ Y'))
      (v := σ.comp ((evalEvalRingHom X' Y').comp (map_closed_sub L))) (by simp) (by simp)) f
  have h2 : σ (algebraMap lie_adjoint_and_bilinear_forms L f) = f.evalEval a b := IsLocalization.lift_eq h_last_hyp f
  have complex_sign_to_zmod2 : ev f (σ X', σ Y') = ev f (a, b) := by
    change f.evalEval (σ X') (σ Y') = f.evalEval a b
    rw [h1, hL, h2]
  intro hinj
  have h3 := Prod.ext_iff.1 (hinj complex_sign_to_zmod2)
  simp only [h_inverse_ext, sigma_y_prime_eq] at h3
  rw [div_eq_iff hra, div_eq_iff hra] at h3
  rcases hab with h4 | h4
  · apply h4
    simp [evalEval_C, h3.1]
  · apply h4
    simp [h3.2]

end ring_hom_extension_valuation

open ring_hom_extension_valuation in
theorem main_theorem_instance_bivariate_transcendence_valuation : ring_hom_extension_valuation := by
  intro h_finite_dim h_intro_40 hPR hQR h_filtration_bound hLP f φ hm hC theta_in_nonunits
  obtain ⟨hli, ⟨i₀, hi₀⟩, degree_bound_eq_2⟩ := theta_in_nonunits
  have hd : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ i₀).elim0
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨D₀, h_greatest_exists, -, result_x⟩ := h_finite_dim f hd hC
  obtain ⟨D, hD⟩ := derivation_module_independence (K := E) _ Algebra.toModule D₀
  have rep_zero_witness : D (ι (C X)) = 1 := by rw [hD, h_greatest_exists]
  have mul_ineq : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := fun z => by rw [hD, result_x]
  let φ' : Fin (n + 1) → lie_adjoint_and_bilinear_forms := fun i => φ (Fin.cast hn.symm i)
  have h_ring_extension : LinearIndependent ℚ⟮ι f⟯ fun i => ι (φ' i) :=
    hli.comp (Fin.cast hn.symm) (Fin.cast_injective _)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := h_intro_40 E D ℚ⟮ι f⟯ n (fun i => ι (φ' i)) mul_ineq h_ring_extension
  obtain ⟨τ, hτ⟩ := h_filtration_bound E D
  have h_sum_elim := taylor_series_of_derivative_one D τ hτ rep_zero_witness
  have h_embed_fixed : τ (ι f) = PowerSeries.C (ι f) :=
    taylor_series_of_kernel_element D τ hτ ((mul_ineq _).2 (mem_adjoin_simple_self ℚ (ι f)))
  have h_card_bound_43 : ∀ g : lie_adjoint_and_bilinear_forms, aevalAeval (τ (ι (C X))) (τ (ι X)) (map_closed_sub E g) = τ (ι g) := fun g =>
    aeval_eval_eq_ring_hom (τ.comp (algebraMap lie_adjoint_and_bilinear_forms E)) _ _ rfl rfl g
  have hη : PowerSeries.constantCoeff (τ (ι X)) = ι X := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ]
    simp
  let F : E[X][X] := map_closed_sub E f - C (C (ι f))
  let Φ : E[X][X] := ∑ i, C (C (c i)) * map_closed_sub E (φ' i)
  have tau_eval_bound : (map_closed_sub E f).Monic := hm.map _
  have h_deg_le_e : (map_closed_sub E f).natDegree = n + 1 := by
    rw [← hn]
    exact hm.natDegree_map _
  have h_approx_5 : F.natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, h_deg_le_e]; omega), h_deg_le_e]
  have h_measurable : F.Monic := tau_eval_bound.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree tau_eval_bound.ne_zero, h_deg_le_e]
    exact_mod_cast Nat.succ_pos n))
  have hF0 : aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) F = 0 := by
    rw [← h_sum_elim]
    simp only [F, map_sub, h_card_bound_43, h_embed_fixed, aevalAeval_C, aeval_C, PowerSeries.algebraMap_eq, sub_self]
  have homogeneous_poly_deriv_at_zero : (derivative F).evalEval (ι (C X)) (PowerSeries.constantCoeff (τ (ι X))) ≠ 0 := by
    have h1 : derivative F = map_closed_sub E (derivative f) := by
      simp [F, map_closed_sub, derivative_map]
    rw [hη, h1, eval_eq_ring_hom (algebraMap lie_adjoint_and_bilinear_forms E) (ι (C X)) (ι X) rfl rfl]
    intro h0
    have h2 := derivative_eq_zero.1
      (IsFractionRing.injective lie_adjoint_and_bilinear_forms E (h0.trans (map_zero _).symm))
    omega
  have hcoeff : ∀ j, PowerSeries.coeff j (aevalAeval (τ (ι (C X))) (τ (ι X)) Φ) =
      (∑ i, c i * D^[j] (ι (φ' i))) / j.factorial := by
    intro j
    simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, h_card_bound_43, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, hτ, Finset.sum_div, mul_div_assoc]
  have add_order_eq_n : (aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) Φ).order = n := by
    rw [← h_sum_elim, PowerSeries.order_eq_nat]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hcoeff]
      exact div_ne_zero hc₂ (by exact_mod_cast n.factorial_ne_zero)
    · rw [hcoeff, hc₁ j hj, zero_div]
  have hunit : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω]
      (O : ValuationSubring Ω) (x₀ ρ : Ω), (∀ c : E, algebraMap E Ω c ∈ O) → x₀ ∉ O →
      aevalAeval x₀ ρ F = 0 → O.valuation (aevalAeval x₀ ρ Φ / x₀) = 1 := by
    intro Ω _ _ _ _ O x₀ ρ hO hx hF
    have hQ : ∀ g : lie_adjoint_and_bilinear_forms, aevalAeval x₀ ρ (map_closed_sub E g) = aevalAeval x₀ ρ g := fun g =>
      aeval_eval_eq_ring_hom (aevalAeval x₀ ρ : lie_adjoint_and_bilinear_forms →ₐ[ℚ] Ω).toRingHom x₀ ρ (by simp) (by simp) g
    have hfx : aevalAeval x₀ ρ f = algebraMap E Ω (ι f) := by
      rw [← hQ, ← sub_eq_zero]
      simpa [F] using hF
    have hx0 : x₀ ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    choose γ h_card_gamma scaled_norm_sq_le using fun i : Fin (n + 1) =>
      hPR f (φ' i) hm hd (degree_bound_eq_2 _) Ω O x₀ ρ hO hx hfx
    have h_diag_bound : γ ≠ 0 := by
      intro h0
      have h1 := scaled_norm_sq_le (Fin.cast hn i₀)
      have h2 : φ' (Fin.cast hn i₀) = C X := by
        simp only [φ']
        rw [← hi₀]
        rfl
      rw [h2, aevalAeval_X, div_self hx0, h0, Pi.zero_apply, sub_zero, map_one] at h1
      exact lt_irrefl _ h1
    have norm_nonneg_z := hc₃ Ω γ h_diag_bound h_card_gamma
    set z := ∑ i, algebraMap E Ω (c i) * γ i with hz
    have h_z_bounded : z ∈ algebraicClosure E Ω := sum_mem fun i _ =>
      mul_mem (IntermediateField.algebraMap_mem _ _)
        ((mem_algebraicClosure_iff (F := E)).2 ((h_card_gamma i).tower_top (L := E)))
    have h_xj_in_o : z ∈ O := alg_closed_algebraic_implies_in_field O hO ((mem_algebraicClosure_iff).1 h_z_bounded)
    have h_inv_in_field : z⁻¹ ∈ O := alg_closed_algebraic_implies_in_field O hO ((mem_algebraicClosure_iff).1 (inv_mem h_z_bounded))
    have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : O.valuation z = 1 :=
      (O.valuation_eq_one_iff ⟨z, h_xj_in_o⟩).1
        (IsUnit.of_mul_eq_one ⟨z⁻¹, h_inv_in_field⟩ (Subtype.ext (mul_inv_cancel₀ norm_nonneg_z)))
    have hsplit : aevalAeval x₀ ρ Φ / x₀ = z + ∑ i, algebraMap E Ω (c i) *
        (aevalAeval x₀ ρ (φ' i) / x₀ - γ i) := by
      simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, hQ, Finset.sum_div, hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw : O.valuation (∑ i, algebraMap E Ω (c i) * (aevalAeval x₀ ρ (φ' i) / x₀ - γ i)) < 1 :=
      O.valuation.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]
        exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (hO _)) (scaled_norm_sq_le i)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (evaluation_degree_bound_weighted_homogeneity_evaluation_integral ▸ hw), evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
  have hrank : Module.finrank E (E[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 :=
    (hQR E F Φ h_measurable hunit).trans h_approx_5
  obtain ⟨x', y', hxy, kernel_nonzero⟩ := hLP E F Φ (ι (C X)) (τ (ι X)) n hF0 homogeneous_poly_deriv_at_zero add_order_eq_n hrank
  rw [hη] at kernel_nonzero
  refine nonstandard_eval_not_injective f ?_ kernel_nonzero
  rw [← sub_eq_zero]
  simpa [F, evalEval_C] using hxy

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
