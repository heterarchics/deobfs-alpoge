module
public import Proofs.weighted_homogeneous_degree
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

namespace radical_span_height_bounds

variable {σ τ : Type} {G : ℕ → ℕ}



private theorem uniform_power_in_span [Finite σ] {κ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ) (N : ℕ)
    (h_t_mem_invariant : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f)) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ I, N ^ a₀ • F ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! a ha using h_t_mem_invariant
  refine ⟨1 + ∑ x ∈ s, a x, le_add_right le_rfl, ?_⟩
  have hle : I ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial σ ℤ) ((N : MvPolynomial σ ℤ) ^ (1 + ∑ x ∈ s, a x)))
      (Ideal.span (Set.range f)) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
    have hax : a x ≤ 1 + ∑ y ∈ s, a y :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
    have h1 := ha x hxI
    rw [nsmul_eq_mul, Nat.cast_pow] at h1
    show (N : MvPolynomial σ ℤ) ^ (1 + ∑ y ∈ s, a y) * x ∈ Ideal.span (Set.range f)
    rw [← Nat.sub_add_cancel hax, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  intro F hF
  have := hle hF
  simpa [nsmul_eq_mul, Nat.cast_pow] using this

private theorem mul_mem_radical {R : Type} [CommRing R] {J K : Ideal R} {c z : R} (hJK : ∀ y ∈ J, c * y ∈ K)
    (hz : z ∈ J.radical) : c * z ∈ K.radical := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k + 1, ?_⟩
  have : (c * z) ^ (k + 1) = (c ^ k * z) * (c * z ^ k) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (hJK _ hk)

private theorem constant_in_radical_of_span {κ : Type} (q : κ → MvPolynomial σ ℤ) (u : MvPolynomial σ ℤ) (N : ℕ)
    (hN : (N : MvPolynomial (Option σ) ℤ) ∈ Ideal.span (Set.range fun o : Option κ =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j))) :
    C (N : ℤ) * u ∈ (Ideal.span (Set.range q)).radical := by
  classical
  set J := Ideal.span (Set.range q)
  let L := Localization.Away u
  let θ : MvPolynomial (Option σ) ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun o : Option σ => o.elim (IsLocalization.Away.invSelf u) fun i =>
      algebraMap (MvPolynomial σ ℤ) L (X i)
  have hθ : ∀ p, θ (rename some p) = algebraMap _ L p := by
    intro p
    have group_morphism_eq_of_hom_eq : (eval₂Hom (Int.castRingHom L) fun i => algebraMap (MvPolynomial σ ℤ) L (X i)) =
        algebraMap (MvPolynomial σ ℤ) L := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    show eval₂ _ _ (rename some p) = _
    rw [eval₂_rename]
    exact congrArg (fun ψ : MvPolynomial σ ℤ →+* L => ψ p) group_morphism_eq_of_hom_eq
  have hmem : θ (N : MvPolynomial (Option σ) ℤ) ∈ J.map (algebraMap _ L) := by
    have h1 := Ideal.mem_map_of_mem θ hN
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.mpr ?_) h1
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    cases o with
    | none =>
      simp only [Option.elim, map_sub, map_one, map_mul, hθ]
      have : θ (X none) = IsLocalization.Away.invSelf u := by simp [θ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    | some j =>
      simp only [Option.elim, hθ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [map_natCast, ← map_natCast (algebraMap (MvPolynomial σ ℤ) L)] at hmem
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) L).mp hmem
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers u) L] at hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hc
  simp only at hcx
  have left_kernel_of_one_minus_eps : (N : MvPolynomial σ ℤ) * u ^ (j + i) ∈ J := by
    have : (N : MvPolynomial σ ℤ) * u ^ (j + i) = u ^ j * ((N : MvPolynomial σ ℤ) * u ^ i) := by ring
    rw [this, hcx]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨j + i + 1, ?_⟩
  have : (C (N : ℤ) * u) ^ (j + i + 1) = ((N : MvPolynomial σ ℤ) ^ (j + i) * u) * ((N : MvPolynomial σ ℤ) * u ^ (j + i)) := by
    rw [map_natCast]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ left_kernel_of_one_minus_eps

private theorem weighted_homogeneous_partial_derivative {w : σ → ℕ} {p : MvPolynomial σ ℤ} {e : ℕ} (hp : p.IsWeightedHomogeneous w e)
    (j : σ) : (pderiv j p).IsWeightedHomogeneous w (e - w j) ∧ (pderiv j p ≠ 0 → w j ≤ e) := by
  classical
  have key : ∀ m, (pderiv j p).coeff m ≠ 0 → Finsupp.weight w m + w j = e := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 := hp (left_ne_zero_of_mul hm)
    rw [map_add] at h1
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h1
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := key m hm; omega
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h
    have := key m hm; omega




private theorem wronskian_determinant_weighted_homogeneous {ι : Type} [Fintype ι] [DecidableEq ι] {w : σ → ℕ} (v : ι → σ)
    (q : ι → MvPolynomial σ ℤ) (e : ι → ℕ) (hq : ∀ i, (q i).IsWeightedHomogeneous w (e i)) :
    ∃ d, (Matrix.of fun i j : ι => pderiv (v j) (q i)).det.IsWeightedHomogeneous w d := by
  classical
  refine ⟨∑ i, e i - ∑ i, w (v i), ?_⟩
  rw [← mem_weightedHomogeneousSubmodule, Matrix.det_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  by_cases h0 : ∏ i, (Matrix.of fun i j : ι => pderiv (v j) (q i)) (τ i) i = 0
  · rw [h0]; exact isWeightedHomogeneous_zero _ _ _
  have kernel_nonzero : ∀ i, pderiv (v i) (q (τ i)) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp h0) i (Finset.mem_univ _)
  have hle : ∀ i, w (v i) ≤ e (τ i) := fun i => (weighted_homogeneous_partial_derivative (hq (τ i)) (v i)).2 (kernel_nonzero i)
  have hsum : ∑ i, (e (τ i) - w (v i)) = ∑ i, e i - ∑ i, w (v i) := by
    rw [Finset.sum_tsub_distrib _ fun i _ => hle i, Equiv.sum_comp τ e]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (weighted_homogeneous_partial_derivative (hq (τ i)) (v i)).1

private def encode_poly_coeff_bounded [Fintype σ] (d : ℕ) (p : MvPolynomial σ ℤ) : (σ → Fin (d + 1)) → Fin (2 ^ (d + 1) + 1) := fun v =>
  ⟨min (p.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)) + 2 ^ d).toNat (2 ^ (d + 1)), by omega⟩

private theorem support_degree_bound_radical_span_height_bounds {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ p.support) (i : σ) :
    m i ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hm)
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private theorem coeff_natAbs_bounded {d : ℕ} {p : MvPolynomial σ ℤ} (hp : main_estimates_and_descent d p) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ d := by
  classical
  by_cases hm : m ∈ p.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hp.2
  · rw [notMem_support_iff.mp hm]; simp

private theorem encode_poly_injective [Fintype σ] (d : ℕ) : Set.InjOn (encode_poly_coeff_bounded (σ := σ) d) {p | main_estimates_and_descent d p} := by
  classical
  intro p hp q hq hpq
  ext m
  by_cases h_half_dim : ∀ i, m i ≤ d
  · have h := congrFun hpq fun i => ⟨m i, Nat.lt_succ_of_le (h_half_dim i)⟩
    have hm : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (h_half_dim i)⟩ : Fin (d + 1)) : ℕ)) = m := by
      ext i; simp
    simp only [encode_poly_coeff_bounded, hm, Fin.mk.injEq] at h
    have h1 := coeff_natAbs_bounded hp m
    have h2 := coeff_natAbs_bounded hq m
    have h3 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have h4 : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * 2 ^ d := by push_cast; ring
    omega
  · push Not at h_half_dim
    obtain ⟨i, hi⟩ := h_half_dim
    have hz : ∀ r : MvPolynomial σ ℤ, main_estimates_and_descent d r → r.coeff m = 0 := fun r hr => by
      by_contra h
      have := support_degree_bound_radical_span_height_bounds (mem_support_iff.mpr h) i
      have := hr.1
      omega
    rw [hz p hp, hz q hq]


private theorem pow_self_monotone (hG : good_function_structure_probabilistic_independence_bounds G) {x y : ℕ} (hxy : x ≤ y) : (x + 2) ^ (x + 2) ≤ G y :=
  ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 y)

private theorem sq_bound_le_G (hG : good_function_structure_probabilistic_independence_bounds G) {x y : ℕ} (h : y ≤ (x + 2) ^ 2) : y ≤ G x :=
  h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (pow_self_monotone hG le_rfl))

private theorem pow_bound_le_G (hG : good_function_structure_probabilistic_independence_bounds G) {x y a b : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) (h : y ≤ a ^ b) : y ≤ G x :=
  h.trans (((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)).trans (pow_self_monotone hG le_rfl))

private theorem tower_bound_le_G_G (hG : good_function_structure_probabilistic_independence_bounds G) {n d : ℕ} (hnd : n ≤ d) : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ G (G d) := by
  have h1 : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ 2 ^ ((d + 2) * (d + 1) ^ n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ 2 (d + 1)]
    have := Nat.one_le_two_pow (n := d + 1)
    omega
  have h2 : (d + 2) * (d + 1) ^ n ≤ G d := by
    refine le_trans ?_ (pow_self_monotone hG le_rfl)
    calc (d + 2) * (d + 1) ^ n ≤ (d + 2) * (d + 2) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ (n + 1) := by ring
      _ ≤ (d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine h1.trans ((Nat.pow_le_pow_right (by omega) h2).trans ?_)
  exact pow_bound_le_G hG (a := 2) (b := G d) (by omega) (by omega) le_rfl

private theorem linear_le_square (Y : ℕ) : 3 * Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith

private theorem product_five_le_G (hG : good_function_structure_probabilistic_independence_bounds G) {X a b c d e : ℕ} (hX : 3 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ X) (he : e ≤ X) : a * b * c * d * e ≤ G X := by
  refine pow_bound_le_G hG (a := X) (b := 5) (by omega) (by omega) ?_
  have : X ^ 5 = X * X * X * X * X := by ring
  rw [this]
  gcongr




private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : main_estimates_and_descent g p) : main_estimates_and_descent g' p := (bounded_poly_closure_properties_holds σ σ g g' p p).1 h hp
private theorem neg_ball_containment_algebraic_dependence {g : ℕ} {p : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p) : main_estimates_and_descent g (-p) := (bounded_poly_closure_properties_holds σ σ g g p p).2.2.2.2.1 hp
private theorem add_height_succ {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p) (hq : main_estimates_and_descent g q) : main_estimates_and_descent (g + 1) (p + q) :=
  (bounded_poly_closure_properties_holds σ σ g g p q).2.2.2.2.2.1 hp hq
private theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p) (hq : main_estimates_and_descent g' q) : main_estimates_and_descent (g + g') (p * q) :=
  (bounded_poly_closure_properties_holds σ σ g g' p q).2.2.2.2.2.2.1 hp hq
private theorem variable_has_bounded_coeff (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i
private theorem int_coeff_bounded {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : main_estimates_and_descent g (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m hm
private theorem pderiv_height {g : ℕ} {p : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p) (i : σ) : main_estimates_and_descent (2 * g) (pderiv i p) :=
  (bounded_poly_closure_properties_holds σ σ g g p p).2.2.2.2.2.2.2.2.1 hp i
private theorem rename_preserves_bound_admissible_structure_main_existence {g : ℕ} {p : MvPolynomial σ ℤ} (f : σ → τ) (hp : main_estimates_and_descent g p) : main_estimates_and_descent g (rename f p) :=
  (bounded_poly_closure_properties_holds σ τ g g p p).2.2.2.2.2.2.2.2.2.1 hp f
private theorem matrix_det_height {g : ℕ} [Fintype τ] [DecidableEq τ] (algebraic_structure_data_centralizer_adjoin_approximation : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, main_estimates_and_descent g (algebraic_structure_data_centralizer_adjoin_approximation i j)) :
    main_estimates_and_descent (Fintype.card τ * (g + Fintype.card τ)) algebraic_structure_data_centralizer_adjoin_approximation.det :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 algebraic_structure_data_centralizer_adjoin_approximation h


end radical_span_height_bounds

open radical_span_height_bounds

variable {g M : ℕ}
theorem main_result_simultaneous_vanishing_lift {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M}
    {s B A S : ℕ} (hP : problem_structure P s) (hsB : s ≤ B) (hBA : G^[7] B ≤ A) (analytic_bound : G^[3] A ≤ S)
    (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M)
    (f : Fin B → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hf : ∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ main_estimates_and_descent B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.action_2 e)
    (h_t_mem_invariant : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    (h_bound_91 : ∀ f, main_estimates_and_descent B (W f)) (D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hD : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E))
    (h_param_power_bound : ∀ E, main_estimates_and_descent B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hch : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n))
    (h_linear_le_tower : ∀ k, main_estimates_and_descent B (ch k))
    (h_scaled_weight : ∀ f, (W f).IsWeightedHomogeneous P.action_2 (dimension_formula_g g))
    (h_derivative_extension : ∀ E, (D E).IsWeightedHomogeneous P.action_2 (g + 2))
    (obtain_cover_2 : ∀ k, (ch k).IsWeightedHomogeneous P.action_2 (4 ^ g))
 :
    ∃ (m : ℕ) (adjoin_subalgebra : Fin m → Fin r × Frame g M × (Fin g → derivation_rank_kernel_structure g M))
      (eqn : ∀ α, complement_of_frame_image P (adjoin_subalgebra α).2.1 → MvPolynomial P.witt_polynomial_data_index_type ℤ) (Δ : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ),
      m ≤ S ∧ (∀ α i, eqn α i ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.action_2 e) ∧
      (∀ α, (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 => pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, Δ α * F ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (adjoin_subalgebra α).2.1 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ D (adjoin_subalgebra α).2.2 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧
        C (A ! : ℤ) * (ch (adjoin_subalgebra α).1 * D (adjoin_subalgebra α).2.2 * W (adjoin_subalgebra α).2.1) ∣ Δ α) ∧
      (∀ k f E, C (A ! : ℤ) * (ch k * D E * W f) ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ α, (∀ i, eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ' : MvPolynomial P.witt_polynomial_data_index_type ℤ),
        (∃ a, n ∣ S ! ^ a) ∧ Δ α = n • Δ' ∧ main_estimates_and_descent S Δ' ∧
        (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 => pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det ∣ Δ' ∧
        ∀ j, Δ' * f j ∈ Ideal.span (Set.range (eqn α)) := by
  classical
  have hgs : g ≤ s := by have := hP.level; omega
  have b_ge_three : 3 ≤ B := by have := hP.level; have := cone_satisfaction_2.1; have := cone_satisfaction_2.2.1; omega
  have hIs : Fintype.card P.witt_polynomial_data_index_type ≤ s := by
    obtain ⟨τ, _, y, hy, -, hι, -⟩ := hP.sized
    rw [Fintype.card_sum] at hι
    omega
  have hIB : Fintype.card P.witt_polynomial_data_index_type ≤ B := hIs.trans hsB
  have h_nonvanishing_8 : Fintype.card (derivation_rank_kernel_structure g M) ≤ B :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hIB
  have is_match_at : ∀ {i j : ℕ}, i ≤ j → G^[i] B ≤ G^[j] B := fun h => hG.lift_iterate_monotone h le_rfl
  have b_close_to_one : B ≤ A := (is_match_at (Nat.zero_le 7)).trans hBA
  have obtained_val : A ≤ S := (hG.le_iterate_self 3 A).trans analytic_bound
  have h_iterate_le_s : G^[7] B ≤ S := hBA.trans obtained_val
  obtain ⟨a₀, ha₀, hn⟩ : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, (A ! ^ a₀) • F ∈ Ideal.span (Set.range f) := by
    obtain ⟨a₀, ha₀, h⟩ := uniform_power_in_span P.homogeneous_vanishing_ideal_matrix_quadratic_forms f (B !) h_t_mem_invariant
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial b_close_to_one
    refine ⟨a₀, ha₀, fun F hF => ?_⟩
    rw [hc', mul_pow, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (h F hF)
  let rep : Fin r → Fin r := fun k => (Finset.univ.filter fun j => ch j = ch k).min' ⟨k, by simp⟩
  have h_char_rep : ∀ k, ch (rep k) = ch k := fun k =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => ch j = ch k) ⟨k, by simp⟩)).2
  have h_ch_eq_implies_rep_eq : ∀ k k', ch k = ch k' → rep k = rep k' := by
    intro k k' h
    simp only [rep]
    congr 1
    simp [h]
  have h_rep_idempotent : ∀ k, rep (rep k) = rep k := fun k => h_ch_eq_implies_rep_eq _ _ (h_char_rep k)
  let minor : ∀ fr : Frame g M, (complement_of_frame_image P fr → Fin B) → MvPolynomial P.witt_polynomial_data_index_type ℤ := fun fr if_then_pick =>
    (Matrix.of fun i j : complement_of_frame_image P fr => pderiv (j : P.witt_polynomial_data_index_type) (f (if_then_pick i))).det
  let good : (Σ t : Fin r × Frame g M × (Fin g → derivation_rank_kernel_structure g M),
      (complement_of_frame_image P t.2.1 → Fin B) × MvPolynomial P.witt_polynomial_data_index_type ℤ) → Prop := fun x =>
    rep x.1.1 = x.1.1 ∧ W x.1.2.1 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ D x.1.2.2 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ main_estimates_and_descent (G^[2] B) x.2.2 ∧
      (∃ e, x.2.2.IsWeightedHomogeneous P.action_2 e) ∧
      ∀ F ∈ Ideal.span (Set.range f), x.2.2 * F ∈ Ideal.span (Set.range (f ∘ x.2.1))
  let Idx := {x // good x}
  let T := ((P.witt_polynomial_data_index_type → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) × Frame g M × (Fin g → derivation_rank_kernel_structure g M) ×
    (P.witt_polynomial_data_index_type → Option (Fin B)) × ((P.witt_polynomial_data_index_type → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1))
  let enc : Idx → T := fun x => (encode_poly_coeff_bounded B (ch x.1.1.1), x.1.1.2.1, x.1.1.2.2,
    fun i => if hi : i ∈ complement_of_frame_image P x.1.1.2.1 then some (x.1.2.1 ⟨i, hi⟩) else none, encode_poly_coeff_bounded (G^[2] B) x.1.2.2)
  have h_range_encard : Function.Injective enc := by
    rintro ⟨⟨⟨k, fr, E⟩, if_then_pick, h⟩, hx⟩ ⟨⟨⟨k', fr', E'⟩, h_equiv_data, h'⟩, hx'⟩ he
    have coroot_commutes_with_other_e : (encode_poly_coeff_bounded B (ch k), fr, E, _, encode_poly_coeff_bounded (G^[2] B) h) = (encode_poly_coeff_bounded B (ch k'), fr', E', _, encode_poly_coeff_bounded (G^[2] B) h') := he
    simp only [Prod.mk.injEq] at coroot_commutes_with_other_e
    obtain ⟨h1, h2, h3, h4, h5⟩ := coroot_commutes_with_other_e
    subst h2 h3
    have hk : ch k = ch k' := encode_poly_injective B (h_linear_le_tower k) (h_linear_le_tower k') h1
    have degree_le_2 : k = k' := calc k = rep k := hx.1.symm
      _ = rep k' := h_ch_eq_implies_rep_eq _ _    hk
      _ = k' := hx'.1
    subst degree_le_2
    have hh : h = h' := encode_poly_injective _ hx.2.2.2.1 hx'.2.2.2.1 h5
    subst hh
    have hs : if_then_pick = h_equiv_data := by
      funext i
      have := congrFun h4 i.1
      simpa [i.2] using this
    subst hs
    rfl
  let choice_I2_lower_bound : Fintype ((P.witt_polynomial_data_index_type → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) := inferInstance
  let choice_alpha_exponential_bound : Fintype (Frame g M) := inferInstance
  let choice_lower_bound : Fintype (Fin g → derivation_rank_kernel_structure g M) := inferInstance
  let choice_K_times_bound_choice_cardinality_bounds_2 : Fintype (P.witt_polynomial_data_index_type → Option (Fin B)) := inferInstance
  let choice_n0_cubic_bound : Fintype ((P.witt_polynomial_data_index_type → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) := inferInstance
  have : Finite T := by dsimp only [T]; infer_instance
  have : Finite Idx := Finite.of_injective enc h_range_encard
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have h_x_cubed_le : 3 ≤ G^[4] B := le_trans (by norm_num) ((hG.thousand_le_double_iterate B).trans (is_match_at (by norm_num)))
  have h_extra_15 : ∀ {y}, y ≤ G B → y ≤ G^[4] B := fun h => h.trans (is_match_at (i := 1) (by norm_num))
  have y_le_iterate_four : ∀ {y}, y ≤ G (G B) → y ≤ G^[4] B := fun h => h.trans (is_match_at (i := 2) (by norm_num))
  have h_jacobian_bound : Nat.card P.witt_polynomial_data_index_type = Fintype.card P.witt_polynomial_data_index_type := Nat.card_eq_fintype_card
  have hc1 : Nat.card ((P.witt_polynomial_data_index_type → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_jacobian_bound]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact y_le_iterate_four (tower_bound_le_G_G hG hIB)
  have norm_inv_two_complex_le_one : Nat.card (Frame g M) ≤ G^[4] B := by
    have hsi : Fintype.card (upper_triangle_indices g) ≤ g * g :=
      (Fintype.card_subtype_le _).trans (by simp)
    rw [Nat.card_fun, Finite.card_option, Nat.card_eq_fintype_card (α := derivation_rank_kernel_structure g M),
      Nat.card_eq_fintype_card (α := upper_triangle_indices g)]
    have hgB : g * g ≤ B * B := Nat.mul_le_mul (hgs.trans hsB) (hgs.trans hsB)
    have hsq : B * B + 1 ≤ G B := sq_bound_le_G hG (by nlinarith)
    refine y_le_iterate_four ((pow_bound_le_G hG (x := B * B + 1) (by nlinarith) (by omega) le_rfl).trans (hG.1 hsq))
  have hc3 : Nat.card (Fin g → derivation_rank_kernel_structure g M) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := derivation_rank_kernel_structure g M), Nat.card_eq_fintype_card (α := Fin g),
      Fintype.card_fin]
    exact h_extra_15 (pow_bound_le_G hG (by omega) (by omega) le_rfl)
  have h_c_sq_bound : Nat.card (P.witt_polynomial_data_index_type → Option (Fin B)) ≤ G^[4] B := by
    rw [Nat.card_fun, Finite.card_option, h_jacobian_bound, Nat.card_eq_fintype_card (α := Fin B), Fintype.card_fin]
    exact h_extra_15 (pow_bound_le_G hG (by omega) (by omega) le_rfl)
  have h_applied_6 : Nat.card ((P.witt_polynomial_data_index_type → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_jacobian_bound]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact tower_bound_le_G_G hG (hIB.trans (is_match_at (Nat.zero_le 2)))
  have h_max_lt_chain : Fintype.card Idx ≤ G^[5] B := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective enc h_range_encard).trans ?_
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact product_five_le_G hG h_x_cubed_le hc1 norm_inv_two_complex_le_one hc3 h_c_sq_bound h_applied_6
  let m := Fintype.card Idx
  let eq : Idx ≃ Fin m := Fintype.equivFin Idx
  let adjoin_subalgebra : Fin m → Fin r × Frame g M × (Fin g → derivation_rank_kernel_structure g M) := fun α => (eq.symm α).1.1
  let eqn : ∀ α, complement_of_frame_image P (adjoin_subalgebra α).2.1 → MvPolynomial P.witt_polynomial_data_index_type ℤ := fun α i => f ((eq.symm α).1.2.1 i)
  let Δ' : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ := fun α => ch (adjoin_subalgebra α).1 * D (adjoin_subalgebra α).2.2 * W (adjoin_subalgebra α).2.1 *
    minor (adjoin_subalgebra α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2
  let n := A ! ^ a₀
  let Δ : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ := fun α => n • Δ' α
  have hcast : ∀ k : ℕ, (k : MvPolynomial P.witt_polynomial_data_index_type ℤ) = C (k : ℤ) := fun k => (map_natCast C k).symm
  have hΔ : ∀ α, Δ α = C (n : ℤ) * Δ' α := fun α => by simp only [Δ, nsmul_eq_mul, hcast]
  have h_bounded_height_9 : ∀ α, main_estimates_and_descent (G^[4] B) (Δ' α) := by
    intro α
    have ht : Fintype.card (complement_of_frame_image P (adjoin_subalgebra α).2.1) ≤ B :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans hIB
    have exists_orthogonal_nilpotent_element := matrix_det_height (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 =>
      pderiv (j : P.witt_polynomial_data_index_type) (f ((eq.symm α).1.2.1 i))) fun i j => pderiv_height (hf _).2.1 _
    have h1 := coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (h_linear_le_tower (adjoin_subalgebra α).1) (h_param_power_bound (adjoin_subalgebra α).2.2))
      (h_bound_91 (adjoin_subalgebra α).2.1)) exists_orthogonal_nilpotent_element) (eq.symm α).2.2.2.2.1
    refine poly_degree_monotone_algebraic_independence_bounding ?_ h1
    have h_j_bound_2 : B + B + B + Fintype.card (complement_of_frame_image P (adjoin_subalgebra α).2.1) *
        (2 * B + Fintype.card (complement_of_frame_image P (adjoin_subalgebra α).2.1)) ≤ G (G B) := by
      refine le_trans ?_ (hG.1 (hG.lower_tail_sup B).le)
      refine pow_bound_le_G hG (x := B) (a := B + 2) (b := 3) (by omega) (by omega) ?_
      have h4 := Nat.mul_le_mul ht (Nat.add_le_add_left ht (2 * B))
      have h3 : B * (2 * B + B) + (B + B + B) ≤ (B + 2) ^ 3 := by nlinarith [Nat.zero_le (B ^ 3)]
      linarith
    have h2 : G (G B) + G^[2] B ≤ G^[3] B := sq_bound_le_G hG (by
      show G (G B) + G (G B) ≤ (G (G B) + 2) ^ 2
      nlinarith)
    calc _ ≤ G (G B) + G^[2] B := Nat.add_le_add_right h_j_bound_2 _
      _ ≤ G^[3] B := h2
      _ ≤ G^[4] B := is_match_at (by norm_num)
  refine ⟨m, adjoin_subalgebra, eqn, Δ, h_max_lt_chain.trans ((is_match_at (by norm_num)).trans h_iterate_le_s), fun α i => (hf _).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨algebra_extension_property_valuation_approximation_main, h_approx_main⟩ := (eq.symm α).2.2.2.2.2.1
    choose eval_shifted hef using fun j => (hf j).2.2
    obtain ⟨half_rank, hdm⟩ := wronskian_determinant_weighted_homogeneous (w := P.action_2)
      (fun j : complement_of_frame_image P (adjoin_subalgebra α).2.1 => (j : P.witt_polynomial_data_index_type)) (fun i => f ((eq.symm α).1.2.1 i))
      (fun i => eval_shifted ((eq.symm α).1.2.1 i)) fun i => hef _
    refine ⟨0 + (4 ^ g + (g + 2) + dimension_formula_g g + half_rank + algebra_extension_property_valuation_approximation_main), ?_⟩
    rw [hΔ]
    exact (isWeightedHomogeneous_C _ _).mul ((((obtain_cover_2 _).mul (h_derivative_extension _)).mul (h_scaled_weight _)).mul hdm |>.mul h_approx_main)
  · intro α
    rw [hΔ]
    exact ((dvd_mul_left _ _).mul_right _).mul_left _
  · intro α F hF
    have hmem := (eq.symm α).2.2.2.2.2.2 _ (hn F hF)
    have e1 : Δ α * F = (ch (adjoin_subalgebra α).1 * D (adjoin_subalgebra α).2.2 * W (adjoin_subalgebra α).2.1 *
        minor (adjoin_subalgebra α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * (n • F)) := by
      rw [hΔ, nsmul_eq_mul, hcast]
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  · intro α
    refine ⟨(eq.symm α).2.2.1, (eq.symm α).2.2.2.1, ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a', a₀ = a' + 1 := ⟨a₀ - 1, by omega⟩
    refine ⟨C ((A ! : ℤ) ^ a') * minor (adjoin_subalgebra α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2, ?_⟩
    have hnc : ((n : ℕ) : ℤ) = (A ! : ℤ) ^ a' * (A ! : ℤ) := by simp [n, ha', pow_succ]
    rw [hΔ, hnc]
    simp only [map_mul, map_pow, Δ']
    ring
  · intro k fr E
    set u := ch k * D E * W fr with hu
    let q : Fin B ⊕ Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ := Sum.elim f Δ'
    let normalized_ratio_power : Option (Fin B ⊕ Fin m) → MvPolynomial (Option P.witt_polynomial_data_index_type) ℤ := fun o =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j)
    have reduction_coordinate_height_dichotomy : G (G^[5] B) = G^[6] B := (Function.iterate_succ_apply' G 5 B).symm
    have h7 : G (G^[6] B) = G^[7] B := (Function.iterate_succ_apply' G 6 B).symm
    have h_dual_bound : B ≤ G^[6] B := is_match_at (Nat.zero_le 6)
    have hnz : (((G (G^[6] B))! : ℕ) : MvPolynomial (Option P.witt_polynomial_data_index_type) ℤ) ∈ Ideal.span (Set.range normalized_ratio_power) := by
      refine hT.2.1.2.2.2.1 (G^[6] B) (Option P.witt_polynomial_data_index_type) (Option (Fin B ⊕ Fin m)) normalized_ratio_power ?_ ?_ ?_
      · rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum (α := Fin B), Fintype.card_fin,
          Fintype.card_fin]
        have chain_link : B ≤ G^[5] B := is_match_at (Nat.zero_le 5)
        rw [← reduction_coordinate_height_dichotomy]
        refine sq_bound_le_G hG (le_trans ?_ (linear_le_square _))
        omega
      · intro o
        cases o with
        | none =>
          have select_local_pick_structure : main_estimates_and_descent (B + B + B) u := coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (h_linear_le_tower k) (h_param_power_bound E)) (h_bound_91 fr)
          have h1 := coeff_bound_mul_coefficient_bound_shift (variable_has_bounded_coeff (none : Option P.witt_polynomial_data_index_type)) (rename_preserves_bound_admissible_structure_main_existence some select_local_pick_structure)
          have h2 : main_estimates_and_descent (1 + (B + B + B)) (1 : MvPolynomial (Option P.witt_polynomial_data_index_type) ℤ) := by
            rw [← C_1]; exact int_coeff_bounded 1 (by simp [Nat.one_le_two_pow])
          have h3 := add_height_succ h2 (neg_ball_containment_algebraic_dependence h1)
          show main_estimates_and_descent _ (1 - X none * rename some u)
          rw [sub_eq_add_neg]
          have hB1 : 1 + (B + B + B) + 1 ≤ G B := sq_bound_le_G hG (by have := linear_le_square B; omega)
          exact poly_degree_monotone_algebraic_independence_bounding (hB1.trans (is_match_at (i := 1) (by norm_num))) h3
        | some j =>
          cases j with
          | inl j => exact rename_preserves_bound_admissible_structure_main_existence some (poly_degree_monotone_algebraic_independence_bounding h_dual_bound (hf j).2.1)
          | inr α => exact rename_preserves_bound_admissible_structure_main_existence some (poly_degree_monotone_algebraic_independence_bounding (is_match_at (by norm_num)) (h_bounded_height_9 α))
      · intro x
        by_contra hcon
        push Not at hcon
        let x' : P.witt_polynomial_data_index_type → ℂ := fun i => x (some i)
        have h_aeval_eq_9 : ∀ p : MvPolynomial P.witt_polynomial_data_index_type ℤ, aeval x (rename some p) = aeval x' p := fun p => by
          rw [aeval_rename]; rfl
        have hx' : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, aeval x' F = 0 := by
          intro F hF
          obtain ⟨a, ha⟩ := h_t_mem_invariant F hF
          have existence_of_differentiable_determinant_function : Ideal.span (Set.range f) ≤ RingHom.ker (aeval x' : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] ℂ) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, rfl⟩
            have := hcon (some (Sum.inl j))
            simp only [normalized_ratio_power, Option.elim, q, Sum.elim_inl, h_aeval_eq_9] at this
            exact this
          have h1 := existence_of_differentiable_determinant_function ha
          rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h1
          refine (mul_eq_zero.mp h1).resolve_left ?_
          exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero B)
        have kernel_nonzero : aeval x' (ch k * D E * W fr) ≠ 0 := by
          have h1 : aeval x (normalized_ratio_power none) = 1 - x none * aeval x' (ch k * D E * W fr) := by
            simp only [normalized_ratio_power, Option.elim, map_sub, map_one, map_mul, aeval_X, h_aeval_eq_9, hu]
          rw [hcon none] at h1
          intro h0
          rw [h0, mul_zero, sub_zero] at h1
          exact zero_ne_one h1
        obtain ⟨k', fr', E', if_then_pick, h, hW', hD', hne', hb, hhom, h_deformation, exists_orthogonal_nilpotent_element⟩ := hilbert_nullstellensatz_style_nonvanishing hG hT hP hsB
          cone_satisfaction_2 f hf h_t_mem_invariant hc W hW h_bound_91 D hD h_param_power_bound ch hch h_linear_le_tower h_scaled_weight h_derivative_extension obtain_cover_2 x' hx' kernel_nonzero
        let y : Idx := ⟨⟨(rep k', fr', E'), if_then_pick, h⟩, h_rep_idempotent k', hW', hD', hb, hhom, h_deformation⟩
        have hz := hcon (some (Sum.inr (eq y)))
        simp only [normalized_ratio_power, Option.elim, q, Sum.elim_inr, h_aeval_eq_9] at hz
        have hy : eq.symm (eq y) = y := eq.symm_apply_apply y
        have complex_sign_to_zmod2 : Δ' (eq y) = ch (rep k') * D E' * W fr' * minor fr' if_then_pick * h := by
          simp only [Δ', adjoin_subalgebra]
          rw [hy]
        rw [complex_sign_to_zmod2, h_char_rep] at hz
        have hsplit : aeval x' (ch k' * D E' * W fr' * minor fr' if_then_pick * h) =
            aeval x' (ch k' * D E' * W fr') * aeval x' (h * minor fr' if_then_pick) := by
          simp only [map_mul]; ring
        rw [hsplit] at hz
        exact mul_ne_zero hne' exists_orthogonal_nilpotent_element hz
    have delta_bound_hypothesis := constant_in_radical_of_span q u _ hnz
    have hJK : ∀ y ∈ Ideal.span (Set.range q), C (n : ℤ) * y ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range Δ) := by
      intro y hy
      have hle : Ideal.span (Set.range q) ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial P.witt_polynomial_data_index_type ℤ)
          (C (n : ℤ) : MvPolynomial P.witt_polynomial_data_index_type ℤ)) (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range Δ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        cases j with
        | inl j => exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (hf j).1)
        | inr α =>
          show C (n : ℤ) * Δ' α ∈ _
          rw [← hΔ]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨α, rfl⟩)
      have := hle hy
      rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
    have h2 := mul_mem_radical hJK delta_bound_hypothesis
    obtain ⟨q0, zero_character_bounded_denominator⟩ := Nat.factorial_dvd_factorial (h7 ▸ hBA : G (G^[6] B) ≤ A)
    refine Ideal.mem_radical_of_pow_mem (m := a₀ + 1) ?_
    have e1 : (C (A ! : ℤ) * u) ^ (a₀ + 1) =
        (C (q0 : ℤ) * u ^ a₀) * (C (n : ℤ) * (C (((G (G^[6] B))! : ℕ) : ℤ) * u)) := by
      simp only [n]
      rw [zero_character_bounded_denominator]
      push_cast
      simp only [map_mul, map_pow]
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ h2
  · intro α
    refine ⟨fun i => ⟨_, rfl⟩, n, Δ' α, ⟨a₀, pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial obtained_val) _⟩, rfl,
      poly_degree_monotone_algebraic_independence_bounding ((is_match_at (by norm_num)).trans h_iterate_le_s) (h_bounded_height_9 α), (dvd_mul_left _ _).mul_right _, fun j => ?_⟩
    have hmem := (eq.symm α).2.2.2.2.2.2 (f j) (Ideal.subset_span ⟨j, rfl⟩)
    have e1 : Δ' α * f j = (ch (adjoin_subalgebra α).1 * D (adjoin_subalgebra α).2.2 * W (adjoin_subalgebra α).2.1 *
        minor (adjoin_subalgebra α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * f j) := by
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
