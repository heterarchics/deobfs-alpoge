module
public import Proofs.weighted_homogeneous_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial descent_data_frobenius_lifting

namespace weighted_homogeneous_quotient_lift

private theorem aeval_preserves_weighted_homogeneity_graded_kernel_cone {σ R M : Type} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem lagrange_nodal_basis_vanishing {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

private theorem quotient_mk_commutes_aeval_int {σ S : Type} [CommRing S] (I : Ideal S) (x : σ → S)
    (G : MvPolynomial σ ℤ) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

private theorem quotient_mk_commutes_aeval_field {σ k S : Type} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
    (x : σ → S) (G : MvPolynomial σ k) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

variable {𝒞 : Cone} {g : ℕ} {𝓗 : cone_polynomial_data 𝒞 g} {k : Type} [Field k]

private theorem property_quotient_lift_weighted_homogeneous_quotient_lift_2 {p : ℕ} {S : Type} [CommRing S] (I : Ideal S) {x : 𝒞.θ ⊕ 𝒞.η → S}
    {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → S} (hδ : is_good_delta p 𝒞.I x δ) :
    is_good_delta p 𝒞.I (fun l => Ideal.Quotient.mk I (x l)) fun G => Ideal.Quotient.mk I (δ G) := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun G hG => by dsimp only; rw [hδ.2 G hG, map_zero]⟩
  · try dsimp only
    rw [hδ.1.map_add, map_sub, map_add, map_mul, map_one, artin_hasse_ring_hom_compatible]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, quotient_mk_commutes_aeval_int]
    try rfl
  · try dsimp only
    rw [hδ.1.map_mul, map_add, map_mul, map_mul, map_pow, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, quotient_mk_commutes_aeval_int]
    try rfl

private theorem property_quotient_lift_weighted_homogeneous_quotient_lift_3 {S : Type} [CommRing S] (I : Ideal S) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (ratio_le_sum_cross : cone_polynomial_data.busemann_retraction_structure 𝒞 x v) :
    cone_polynomial_data.busemann_retraction_structure 𝒞 (fun l => Ideal.Quotient.mk I (x l)) fun l => Ideal.Quotient.mk I (v l) :=
  fun G hG => by
    have := congrArg (Ideal.Quotient.mk I) (ratio_le_sum_cross G hG)
    simp only [map_sum, map_mul, quotient_mk_commutes_aeval_int, map_zero] at this
    exact this

private def scaled_hyperdef {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) (P : ι → 𝓗.labeling_data k) :
    𝓗.labeling_data k where
  Label := Σ ω, (P ω).Label
  const l f e := E l.1 * (P l.1).const l.2 f e
  lin l f e c := E l.1 * (P l.1).lin l.2 f e c

private theorem scaled_hyperdef_eval {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)
    (P : ι → 𝓗.labeling_data k) {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S)
    (ξ : 𝒞.θ → S) (l : (scaled_hyperdef E P).Label) (f : 𝒞.Φ) (e : 𝓗.E) :
    (scaled_hyperdef E P).pullback_section_to_ring x ξ l f e = aeval x (E l.1) * (P l.1).pullback_section_to_ring x ξ l.2 f e := by
  simp only [cone_polynomial_data.labeling_data.pullback_section_to_ring, scaled_hyperdef, map_mul, mul_add, Finset.mul_sum, mul_assoc]

private theorem weighted_homogeneous_existence (𝓗 : cone_polynomial_data 𝒞 g) (p : ℕ) [IsAlgClosed k] [DecidableEq k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {q : Polynomial ℤ} (b : ℕ)
    (bounded_integral_power_and_root : root.IsWeightedHomogeneous 𝒞.action_2 0) (hq : q.Monic)
    (h_q_bound_4 : Polynomial.aeval root q ∈ 𝒞.I) (hsep : (q.map (Int.castRingHom k)).Separable)
    (valuation_bound_estimate_discriminant_solution_decomposition : ∀ ω : k, Polynomial.aeval ω q = 0 → ∃ P : 𝓗.labeling_data k, weighted_homogeneous_solution_structure 𝓗 root p b ω P) :
    ∃ P : 𝓗.labeling_data k,
      (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.action_2 (p * (𝒞.k₁ + 1) + b) ∧
        ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.action_2 (p * 𝒞.k₁ + b)) ∧
      (∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.is_open_point x → P.labeling_properties p x) ∧
      ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.is_open_point x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
        LinearIndependent k fun j l => P.pullback_section_to_ring x ξ l f (E₀ j) := by
  have q_in_weight_submodule : q.map (Int.castRingHom k) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom k)).roots.toFinset with hs
  have h_nodal_eq_map : Lagrange.nodal s id = q.map (Int.castRingHom k) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : k, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots q_in_weight_submodule, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
  choose P hP using fun ω : s => valuation_bound_estimate_discriminant_solution_decomposition ω ((hmem ω).mp ω.2)
  set E : s → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k := fun ω =>
    Polynomial.aeval (map (Int.castRingHom k) root) (Lagrange.basis s id ω) with h_etale_chart_3
  have hE : ∀ {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S) (ω : s),
      aeval x (E ω) = Polynomial.aeval (aeval x root) (Lagrange.basis s id ω) := by
    intro S _ _ x ω
    rw [h_etale_chart_3, ← Polynomial.aeval_algHom_apply, ← algebraMap_int_eq, aeval_map_algebraMap]
  have monic_power_data : ∀ ω, (E ω).IsWeightedHomogeneous 𝒞.action_2 0 := fun ω =>
    aeval_preserves_weighted_homogeneity_graded_kernel_cone (fun d hd => bounded_integral_power_and_root fun h => hd (by rw [coeff_map, h, map_zero])) _
  have h_aeval_vanishing : ∀ {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S), (∀ G ∈ 𝒞.I, aeval x G = 0) →
      Polynomial.aeval (aeval x root) q = 0 := fun x hx => by
    rw [Polynomial.aeval_algHom_apply]; exact hx _ h_q_bound_4
  refine ⟨scaled_hyperdef E P, fun l f e => ?_, fun S _ _ x hx => ?_, fun x hx f E₀ kernel_nonzero ξ => ?_⟩
  · obtain ⟨h1, h2⟩ := (hP l.1).weight l.2 f e
    refine ⟨?_, fun c => ?_⟩ <;> dsimp only [scaled_hyperdef]
    · simpa only [zero_add] using (monic_power_data l.1).mul h1
    · simpa only [zero_add] using (monic_power_data l.1).mul (h2 c)
  · have hr : Polynomial.aeval (aeval x root) (Lagrange.nodal s id) = 0 := by
      rw [h_nodal_eq_map, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]; exact h_aeval_vanishing x hx.1
    have h_forall_b_y : ∀ (ω : s) (a : S),
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) a = 0 →
        aeval x (E ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [hE, mul_left_comm, lagrange_nodal_basis_vanishing ω.2 hr, mul_zero]
    have hL : ∀ ω : s, (P ω).labeling_properties p
        fun l => Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) (x l) := by
      intro ω
      refine (hP ω).f_is_additive _ _ ⟨fun G hG => ?_, ?_⟩ ?_
      · exact (quotient_mk_commutes_aeval_int _ x G).symm.trans (by rw [hx.1 G hG, map_zero])
      · obtain ⟨α, hα⟩ := hx.2
        exact ⟨α, (quotient_mk_commutes_aeval_int _ x _) ▸ hα.map _⟩
      · exact (quotient_mk_commutes_aeval_int _ x root).symm.trans ((Ideal.Quotient.eq.mpr
          (Ideal.mem_span_singleton_self _)).trans (Ideal.Quotient.mk_algebraMap _ _ _))
    have complex_sign_to_zmod2 : ∀ (ω : s) (ξ : 𝒞.θ → S) l f e,
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) ((P ω).pullback_section_to_ring x ξ l f e) =
          (P ω).pullback_section_to_ring (fun l => Ideal.Quotient.mk _ (x l)) (fun c => Ideal.Quotient.mk _ (ξ c))
            l f e := by
      intro ω ξ l f e
      simp only [cone_polynomial_data.labeling_data.pullback_section_to_ring, map_add, map_sum, map_mul, quotient_mk_commutes_aeval_field]
    refine ⟨fun l f e => ?_, fun δ hδ l f f' e => ?_, fun ξ l f e E₀ => ?_,
      fun v ratio_le_sum_cross a f E₀ hu off_diagonal_block z_decomposition l => ?_⟩
    · have key : ∑ c, aeval x ((scaled_hyperdef E P).lin l f e c) * x (.inl c) ^ p =
          aeval x (E l.1) * ∑ c, aeval x ((P l.1).lin l.2 f e c) * x (.inl c) ^ p := by
        simp only [scaled_hyperdef, map_mul, Finset.mul_sum, mul_assoc]
      rw [key]
      refine h_forall_b_y l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, quotient_mk_commutes_aeval_field]
      exact (hL l.1).euler l.2 f e
    · have h := (hL l.1).cross _ (property_quotient_lift_weighted_homogeneous_quotient_lift_2 _ hδ) l.2 f f' e
      rw [scaled_hyperdef_eval, scaled_hyperdef_eval]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝒞.W f') ^ p * (P l.1).pullback_section_to_ring x (fun c => δ (X (.inl c))) l.2 f e -
            aeval x (𝒞.W f) ^ p * (P l.1).pullback_section_to_ring x (fun c => δ (X (.inl c))) l.2 f' e) = 0 := by
        rw [map_sub, map_mul, map_mul, map_pow, map_pow, quotient_mk_commutes_aeval_int, quotient_mk_commutes_aeval_int, complex_sign_to_zmod2, complex_sign_to_zmod2,
          sub_eq_zero]
        exact h
      linear_combination h_forall_b_y l.1 _ h'
    · have h := (hL l.1).cramer (fun c => Ideal.Quotient.mk _ (ξ c)) l.2 f e E₀
      simp only [scaled_hyperdef_eval]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝓗.D E₀) ^ p * (P l.1).pullback_section_to_ring x ξ l.2 f e -
            ∑ j, 𝓗.embed_option_sigma x E₀ e j ^ p * (P l.1).pullback_section_to_ring x ξ l.2 f (E₀ j)) = 0 := by
        simp only [map_sub, map_mul, map_pow, map_sum, quotient_mk_commutes_aeval_int, complex_sign_to_zmod2, cone_polynomial_data.embed_option_sigma]
        rw [sub_eq_zero]
        simp only [cone_polynomial_data.embed_option_sigma] at h
        exact h
      rw [show ∑ j, 𝓗.embed_option_sigma x E₀ e j ^ p * (aeval x (E l.1) * (P l.1).pullback_section_to_ring x ξ l.2 f (E₀ j)) =
          aeval x (E l.1) * ∑ j, 𝓗.embed_option_sigma x E₀ e j ^ p * (P l.1).pullback_section_to_ring x ξ l.2 f (E₀ j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      linear_combination h_forall_b_y l.1 _ h'
    · have h := (hL l.1).flat _ (property_quotient_lift_weighted_homogeneous_quotient_lift_3 _ ratio_le_sum_cross) a f E₀ (by
          have := hu.map (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
          simp only [map_mul, quotient_mk_commutes_aeval_int] at this ⊢
          exact this) (fun e => Ideal.Quotient.mk _ (off_diagonal_block e)) (fun e' => by
          have := congrArg (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
            (z_decomposition e')
          simp only [cone_polynomial_data.swap_properties, map_sum, map_mul, quotient_mk_commutes_aeval_int, map_zero] at this ⊢
          exact this) l.2
      have key : ∑ e, ∑ c, off_diagonal_block e ^ p * aeval x ((scaled_hyperdef E P).lin l f e c) * v (.inl c) ^ p =
          aeval x (E l.1) *
            ∑ e, ∑ c, off_diagonal_block e ^ p * aeval x ((P l.1).lin l.2 f e c) * v (.inl c) ^ p := by
        simp only [scaled_hyperdef, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [key]
      refine h_forall_b_y l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, quotient_mk_commutes_aeval_field]
      exact h
  · have hj : aeval x root ∈ s := (hmem _).mpr (h_aeval_vanishing x hx.1)
    have group_local_satisfiability := (hP ⟨_, hj⟩).rank x hx rfl f E₀ kernel_nonzero ξ
    have h1 : Polynomial.aeval (aeval x root) (Lagrange.basis s id ((⟨_, hj⟩ : s) : k)) = 1 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact Lagrange.eval_basis_self (Set.injOn_id _) hj
    have ratio_le_sum_cross : ∀ j l, (scaled_hyperdef E P).pullback_section_to_ring x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j) =
        (P ⟨_, hj⟩).pullback_section_to_ring x ξ l f (E₀ j) := fun j l => by
      refine (scaled_hyperdef_eval E P x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j)).trans ?_
      show aeval x (E ⟨_, hj⟩) * (P ⟨_, hj⟩).pullback_section_to_ring x ξ l f (E₀ j) = _
      rw [hE, h1, one_mul]
    refine LinearIndependent.of_comp (LinearMap.funLeft k k
      (Sigma.mk (β := fun ω : s => (P ω).Label) ⟨_, hj⟩ :
        (P ⟨_, hj⟩).Label → (scaled_hyperdef E P).Label)) ?_
    convert group_local_satisfiability using 1
    funext j l
    exact ratio_le_sum_cross j l

end weighted_homogeneous_quotient_lift

public theorem public_cone_height_bound_main_result : weighted_homogeneous_quotient_lift := by
  classical
  intro 𝒞 g 𝓗 b p₀ hroots p _ hp
  obtain ⟨root, q, bounded_integral_power_and_root, hq, h_q_bound_4, cubic_diophantine_bound_for_helper_fn⟩ := hroots
  obtain ⟨hΔ, hsep, h_cubic_bound_4⟩ := cubic_diophantine_bound_for_helper_fn p hp
  exact weighted_homogeneous_quotient_lift.weighted_homogeneous_existence 𝓗 p b bounded_integral_power_and_root hq h_q_bound_4 hsep fun ω hω => by
    obtain ⟨𝒮, 𝒜, π, h, ℒ, P₀, P, hk, hcol⟩ := h_cubic_bound_4 ω hω
    exact weighted_homogeneous_quotient_lift.main_existence_theorem_weighted_homogeneous_quotient_lift 𝓗 π h P₀ P hΔ hk hcol

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
