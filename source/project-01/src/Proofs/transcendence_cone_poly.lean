module
public import Proofs.cone_transcendence

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

open MvPolynomial bounded_height_framework_2.V.primcodable_structure

def clear {σ : Type} {m : ℕ} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) : Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ a ∈ f.support, ((f.coeff a : ℤ) : Polynomial (MvPolynomial (Fin m) ℤ)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

def homogenize_polynomial_transcendence_cone_existence {m : ℕ} (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i) * g ^ i * Polynomial.C Δ ^ (d - i)

section Clear
variable {S : Type} [CommRing S] {m : ℕ}

theorem clear_eval_identity {σ : Type} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ} (hd : f.totalDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (D : Sˣ) (hD : ψ Δ = D) :
    (clear f p Δ d).eval₂ ψ y = D ^ d * aeval (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [clear, Polynomial.eval₂_finset_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  have hc : ∀ c : ℤ, (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := fun c => by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  simp only [Polynomial.eval₂_mul, hc, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, hD, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_int_eq,
    eq_intCast]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-((f.coeff a : S) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

theorem homogenize_eval_identity (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ}
    (hd : Q.natDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (homogenize_polynomial_transcendence_cone_existence Q g Δ d).eval₂ ψ y = D ^ d * Q.eval₂ ψ ((D⁻¹ : Sˣ).1 * g.eval₂ ψ y) := by
  rw [homogenize_polynomial_transcendence_cone_existence, Polynomial.eval₂_finset_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ i = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD]
  rw [he, Nat.add_sub_cancel_left, pow_add, mul_pow]
  linear_combination (-(ψ (Q.coeff i) * g.eval₂ ψ y ^ i * (D : S) ^ e)) * hu

end Clear

theorem eval_commutes_transcendence_cone_existence {ι α β : Type} {m : ℕ} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι)
    (p : Option ι → Polynomial (MvPolynomial (Fin m) ℤ)) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (q : β × α × α) : (weighted_product_term ρ θ u p q).eval₂ ψ y = weighted_product_term ρ θ u (fun o => (p o).eval₂ ψ y) q := by
  simp [weighted_product_term, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem scaling_transcendence_cone_existence {ι α β : Type} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι) (c : S)
    (x : Option ι → S) (q : β × α × α) : weighted_product_term ρ θ u (fun o => c * x o) q = c ^ (ρ + 3) * weighted_product_term ρ θ u x q := by
  simp only [weighted_product_term]; ring

section Model
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') : bounded_height_number_field_conditions g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {σ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g P)
    (hg : g ≤ g') : bounded_univariate_poly_of_mv g' P :=
  ⟨h.1.trans hg, fun k => poly_degree_monotone_algebraic_independence_bounding (h.2 k) hg⟩

theorem cone_data_transcendence_cone_existence.discriminant_nonzero_transcendence_cone_existence (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) : aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w)) M.Δ ≠ 0 := by
  intro h0
  apply M.ne_zero.2.2.1
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_zero]
  apply M.indep
  rw [map_zero, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, h0]

theorem cone_data_transcendence_cone_existence.root_transfer_property (M : cone_data_transcendence_cone_existence s ρ w θ u v T n) {P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)}
    (hP : P.eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y = 0) {S : Type} [CommRing S]
    (t : Fin (n + 2) → S) (y : S) (hF : M.F.eval₂ (aeval t).toRingHom y = 0) :
    P.eval₂ (aeval t).toRingHom y = 0 := by
  obtain ⟨Q, rfl⟩ := (M.minimal P).1 hP
  rw [Polynomial.eval₂_mul, hF, zero_mul]

theorem constant_poly_eval_is_constant {S : Type} [CommRing S] {m : ℕ} (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (c : ℤ) :
    (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := by
  rw [← Polynomial.coe_eval₂RingHom, map_intCast]

theorem cone_data_transcendence_cone_existence.nonempty_extension_exists_transcendence_cone_existence (M : cone_data_transcendence_cone_existence s ρ w θ u v T n)
    (hΔ : M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0) {s₁ s' : ℕ} (c : auxiliary_data_structure_matrix_quadratic_forms s₁ M) (hs : s ≤ s') (hs₁ : s₁ ≤ s') :
    Nonempty (hilbert_irreducibility_data s' ρ w θ u v n) := by
  classical
  let def_weighted_class : Lˣ := Units.mk0 _ M.discriminant_nonzero_transcendence_cone_existence
  have hDL : (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.Δ = def_weighted_class := rfl
  have hinv : ∀ a : L, (def_weighted_class⁻¹ : Lˣ).1 * (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w)) M.Δ * a) = a := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ M.discriminant_nonzero_transcendence_cone_existence]
  have log_height_division_bound : ∀ a : L, (def_weighted_class⁻¹ : Lˣ).1 * a = a / aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w)) M.Δ := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
  have hnum : ∀ o, (def_weighted_class⁻¹ : Lˣ).1 * (M.num o).eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y = cone_target_map T w o := fun o => by
    rw [M.count_coloring_fibers, hinv]
  obtain ⟨hs1, hF, h_deg_le_s, intro_hypothesis_13, hℓ, hoff, -, -, -, -⟩ := M.size
  refine ⟨{
    wt := M.wt
    F := M.F
    Δ := M.Δ
    num := M.num
    ℓ := M.ℓ
    lead := M.lead
    N := M.N
    coeff_invert_map := M.coeff_invert_map
    eqn := M.eqn
    base := M.base
    product := M.product
    rel := c.rel
    res := c.res
    off := M.off
    size := ⟨hs1.trans hs, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 hF hs, poly_degree_monotone_algebraic_independence_bounding h_deg_le_s hs, fun o => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (intro_hypothesis_13 o) hs,
      fun j q => (hℓ j q).trans hs, poly_degree_monotone_algebraic_independence_bounding c.size hs₁, poly_degree_monotone_algebraic_independence_bounding hoff hs⟩
    ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1, hΔ, c.ne_zero, M.ne_zero.2.2.2⟩
    monic := M.monic
    homogeneous := M.homogeneous
    separable := M.separable
    point := ?_
    smooth := c.smooth
    mvpoly_eq_sum_monomials_from_support := M.mvpoly_eq_sum_monomials_from_support }⟩
  obtain ⟨i, j, a, k, ha⟩ := M.unit
  refine ⟨i, j, fun S _ t y D hD pair_weight_measure_pos => ?_⟩
  intro x z
  have h_last_hyp_5 : (aeval t).toRingHom M.Δ = D := hD
  have hu : (D : S) * (D⁻¹ : Sˣ).1 = 1 := Units.mul_inv D
  have hX : ∀ pair_element, (aeval t).toRingHom (X pair_element : MvPolynomial (Fin (n + 2)) ℤ) = t pair_element := fun pair_element => aeval_X t pair_element
  have deriv_integrable_2 : ∀ pair_element, (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom (X pair_element : MvPolynomial (Fin (n + 2)) ℤ) = triple_from_pair M.ℓ ρ θ u (cone_target_map T w) pair_element := fun pair_element => aeval_X _ pair_element
  have h_aeval_equality : (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.Δ = aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w)) M.Δ := rfl
  have tr : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), P.eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y = 0 →
      P.eval₂ (aeval t).toRingHom y = 0 := fun P hP => M.root_transfer_property hP t y pair_weight_measure_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hL := clear_eval_identity f (fun i => M.num (some i)) M.Δ le_rfl (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y def_weighted_class hDL
    have hx : (fun i => (def_weighted_class⁻¹ : Lˣ).1 * (M.num (some i)).eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y) =
        algebraMap K L ∘ w := funext fun i => hnum _
    rw [hx, MvPolynomial.aeval_algebraMap_apply, hf, map_zero, mul_zero] at hL
    have hS := clear_eval_identity f (fun i => M.num (some i)) M.Δ le_rfl (aeval t).toRingHom y D h_last_hyp_5
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · have hL : (a * M.num none * M.num (some (u i)) * M.num (some (v j)) -
        Polynomial.C M.Δ ^ (k + 3)).eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, M.count_coloring_fibers, h_aeval_equality]
      linear_combination (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w)) M.Δ) ^ 3 * ha
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, h_last_hyp_5] at hS
    have hu' : ((D : S) * (D⁻¹ : Sˣ).1) ^ (k + 3) = 1 := by rw [hu, one_pow]
    have h1 : x none * x (some (u i)) * x (some (v j)) * (a.eval₂ (aeval t).toRingHom y * (D⁻¹ : Sˣ).1 ^ k) = 1 := by
      simp only [x]
      linear_combination (D⁻¹ : Sˣ).1 ^ (k + 3) * hS + hu'
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro pair_element
    have hL : ((∑ q, ((M.ℓ pair_element q : ℤ) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * weighted_product_term ρ θ u M.num q) -
        Polynomial.C (M.Δ ^ (ρ + 3) * X pair_element)).eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, constant_poly_eval_is_constant,
        Polynomial.eval₂_C, eval_commutes_transcendence_cone_existence, M.count_coloring_fibers, scaling_transcendence_cone_existence]
      simp only [map_mul, map_pow, h_aeval_equality, deriv_integrable_2]
      simp only [triple_from_pair]
      rw [sub_eq_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, constant_poly_eval_is_constant,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, eval_commutes_transcendence_cone_existence, map_mul, map_pow, h_last_hyp_5, hX] at hS
    have hsum : (∑ q, (M.ℓ pair_element q : S) * weighted_product_term ρ θ u x q) = (D⁻¹ : Sˣ).1 ^ (ρ + 3) *
        ∑ q, (M.ℓ pair_element q : S) * weighted_product_term ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q := by
      simp only [x, scaling_transcendence_cone_existence, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : (∑ q, (M.ℓ pair_element q : S) * weighted_product_term ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q) =
        (D : S) ^ (ρ + 3) * t pair_element := sub_eq_zero.mp hS
    rw [hsum, h2, ← mul_assoc, ← mul_pow, mul_comm ((D⁻¹ : Sˣ).1), hu, one_pow, one_mul]
  · funext pair_element
    have hL : (M.coeff_invert_map (M.base pair_element) - Polynomial.C (M.Δ * X pair_element)).eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y = 0 := by
      rw [Polynomial.eval₂_sub, M.poly_eval_vanish.1 pair_element, Polynomial.eval₂_C]
      simp only [map_mul, h_aeval_equality, deriv_integrable_2, sub_self]
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, h_last_hyp_5, hX] at hS
    show (D⁻¹ : Sˣ).1 * _ = t pair_element
    linear_combination (D⁻¹ : Sˣ).1 * hS + t pair_element * hu
  · intro q
    have hL : (Polynomial.C (M.Δ ^ (ρ + 2)) * M.coeff_invert_map (M.product q) -
        (M.lead : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * weighted_product_term ρ θ u M.num q).eval₂
          (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, M.poly_eval_vanish.2 q,
        Polynomial.eval₂_natCast, eval_commutes_transcendence_cone_existence, M.count_coloring_fibers, scaling_transcendence_cone_existence]
      simp only [map_pow, h_aeval_equality]
      ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, eval_commutes_transcendence_cone_existence, map_pow, h_last_hyp_5] at hS
    have hu' : ((D⁻¹ : Sˣ).1 * (D : S)) ^ (ρ + 2) = 1 := by rw [Units.inv_mul, one_pow]
    simp only [z, x, scaling_transcendence_cone_existence]
    linear_combination (-((D⁻¹ : Sˣ).1 * (M.coeff_invert_map (M.product q)).eval₂ (aeval t).toRingHom y)) * hu' +
      (D⁻¹ : Sˣ).1 ^ (ρ + 3) * hS
  · intro r
    have hL := clear_eval_identity (c.rel r) M.coeff_invert_map M.Δ le_rfl (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y def_weighted_class hDL
    have ratio_le_sum_cross : (fun k => (def_weighted_class⁻¹ : Lˣ).1 * (M.coeff_invert_map k).eval₂ (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y) = M.pullback_section_to_ring :=
      funext fun k => log_height_division_bound _
    rw [ratio_le_sum_cross, c.cone_finite_set_vanishing r, mul_zero] at hL
    have hS := clear_eval_identity (c.rel r) M.coeff_invert_map M.Δ le_rfl (aeval t).toRingHom y D h_last_hyp_5
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · intro ceil_t_pow
    have hL := homogenize_eval_identity (M.eqn ceil_t_pow) (M.coeff_invert_map ceil_t_pow) M.Δ le_rfl (aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map T w))).toRingHom M.y def_weighted_class hDL
    rw [log_height_division_bound, M.eval_in_ideal_2 ceil_t_pow, mul_zero] at hL
    have hS := homogenize_eval_identity (M.eqn ceil_t_pow) (M.coeff_invert_map ceil_t_pow) M.Δ le_rfl (aeval t).toRingHom y D h_last_hyp_5
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm

theorem generic_degree_monotone {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.smooth_nonvanishing_theta_structure g w) (hg : g ≤ g') :
    E.smooth_nonvanishing_theta_structure g' w := by
  refine ⟨h.1.trans hg, h.2.1.trans hg, fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h.2.2 l
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb hg, hz⟩

theorem main_composition_theorem_transcendence_cone_existence (cone : approximation_cone_lift) (model : cone_transcendental_construction) (shape : coefficient_bound_shift)
    (cert : hermitian_matrix_identities) : transcendence_cone_existence := by
  intro h_hyp_2 G G' left_kernel_of_one_minus_eps hT E s ρ ι α β γ _ _ _ _ w θ u v T bounded_submodule_family hcard hy ha hu ratio_le_sum_cross
  have hG : good_basis_data G := left_kernel_of_one_minus_eps.1
  obtain ⟨L, _, _, _, X, n, hX, ⟨C⟩⟩ := cone G hG hT E s ρ ι α β w θ u T bounded_submodule_family hcard hy ha hu
  have hs₀ : s ≤ G^[99 ^ 2] s := hG.iterate_G_ge_b _ _
  obtain ⟨M⟩ := model G hG hT E (G^[99 ^ 2] s) ρ n ι α β γ L w θ u v X (generic_degree_monotone bounded_submodule_family hs₀)
    (hcard.trans hs₀) hu ratio_le_sum_cross hX C
  obtain ⟨M', h_degree_cond⟩ := shape G hG _ ρ n ι α β γ E.K L w θ u v X M
  obtain ⟨c⟩ := cert h_hyp_2 G hG hT _ ρ n ι α β γ E.K L w θ u v X M' h_degree_cond
  have hb : ∀ m ≤ 4 * 99 ^ 2, G^[m] s ≤ G' s := fun m hm =>
    (hG.lift_iterate_monotone hm le_rfl).trans ((hG.iterate_le_bounded_iterate (le_trans (by norm_num)
      ((hG.billion_le_triple_iterate s).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)))).trans (by simpa using left_kernel_of_one_minus_eps.2 s))
  have h4 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s))) = G^[4 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  have h3 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s)) = G^[3 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  exact ⟨n, M'.nonempty_extension_exists_transcendence_cone_existence h_degree_cond c (h3.trans_le (hb _ (by norm_num))) (h4.trans_le (hb _ le_rfl))⟩

end Model

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence
