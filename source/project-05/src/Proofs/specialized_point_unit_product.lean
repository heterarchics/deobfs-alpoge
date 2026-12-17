module
public import Proofs.unit_option_evaluation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_with_localization_lift

abbrev specialized_aeval_points (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (R : Type) [CommRing R]
    [Algebra k R] : Type :=
  {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}

private theorem unit_product_at_none {t : ℕ} {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    eval_unit_option (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [eval_unit_option]

section Universal
variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t} (hT : ∀ j, T.chart_covering_bijection j)
  (σ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R], specialized_aeval_points ρ b R → E.tree_truncation_data R)
  (hσ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : specialized_aeval_points ρ b R),
    T.extended_graph_type (E.proj (σ b R x)) b x.1)
  (is_unit_preserved_under_ring_map : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : specialized_aeval_points ρ b R) (y : specialized_aeval_points ρ b S), (∀ l, y.1 l = f (x.1 l)) →
    E.map f (σ b R x) = σ b S y)

include hT in
private theorem scaling_preserves_aeval_vanishing {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : x b = 1 ∧ ∀ i, aeval x (ρ i) = 0) {u : R} (hu : u * x c = 1) :
    (fun l => u * x l) c = 1 ∧ ∀ i, aeval (fun l => u * x l) (ρ i) = 0 := by
  obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT b) hx.1 hx.2
  exact T.valuation_condition_equiv_invariance (T.smul (hT c) hP hu)

include hT in
private theorem lift_poly_to_extended_vars (b c : Fin (r + 1)) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra k V) (x : specialized_aeval_points ρ b V) (y : specialized_aeval_points ρ c V),
      (∀ l, x.1 l = x.1 c * y.1 l) ∧
      (∀ v : V, ∃ (p : MvPolynomial (Fin (r + 1)) k) (n : ℕ), aeval x.1 p = x.1 c ^ n * v) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x' : specialized_aeval_points ρ b R) (y' : specialized_aeval_points ρ c R),
        (∀ l, x'.1 l = x'.1 c * y'.1 l) → ∃ ψ : V →ₐ[k] R, ∀ l, ψ (x.1 l) = x'.1 l ∧ ψ (y.1 l) = y'.1 l := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let g : A := Ideal.Quotient.mk J (X c)
  let V := Localization.Away g
  let pt : Fin (r + 1) → V := fun l => algebraMap A V (Ideal.Quotient.mk J (X l))
  have existence_special_eigenvector : ∀ p, aeval pt p = algebraMap A V (Ideal.Quotient.mk J p) := fun p => by
    have h : (aeval pt : MvPolynomial (Fin (r + 1)) k →ₐ[k] V) =
        (IsScalarTower.toAlgHom k A V).comp (Ideal.Quotient.mkₐ k J) :=
      MvPolynomial.algHom_ext fun l => by simp [pt]; rfl
    exact DFunLike.congr_fun h p
  have hb : pt b = 1 := by
    show algebraMap A V (Ideal.Quotient.mk J (X b)) = 1
    rw [← map_one (algebraMap A V), ← map_one (Ideal.Quotient.mk J)]
    congr 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hρ : ∀ i, aeval pt (ρ i) = 0 := fun i => by
    have hmem : ρ i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [existence_special_eigenvector, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  let w : V := IsLocalization.Away.invSelf g
  have hw : w * pt c = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf g
  refine ⟨V, inferInstance, inferInstance, ⟨pt, hb, hρ⟩, ⟨fun l => w * pt l, scaling_preserves_aeval_vanishing hT ⟨hb, hρ⟩ hw⟩, fun l => ?_,
    fun v => ?_, fun R _ _ x' y' hxy => ?_⟩
  · show pt l = pt c * (w * pt l)
    rw [← mul_assoc, mul_comm (pt c), hw, one_mul]
  · obtain ⟨⟨a, m⟩, boolean_component_weight⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) v
    change IsLocalization.mk' V a m = v at boolean_component_weight
    subst boolean_component_weight
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨p, n, ?_⟩
    show aeval pt p = pt c ^ n * _
    rw [existence_special_eigenvector, ← IsLocalization.mk'_spec' V (Ideal.Quotient.mk J p) m, ← hn, map_pow]
  · have existence_of_differentiable_determinant_function : J ≤ RingHom.ker (aeval x'.1 : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro p (rfl | ⟨i, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one]
        rw [x'.2.1, sub_self]
      · exact x'.2.2 i
    let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval x'.1) fun p hp => existence_of_differentiable_determinant_function hp
    have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval x'.1 p := fun p => rfl
    have hu : IsUnit (φ g) := by
      rw [hφ, aeval_X]
      exact IsUnit.of_mul_eq_one (y'.1 b) (by rw [← hxy b, x'.2.1])
    let ψ : V →ₐ[k] R := IsLocalization.Away.liftAlgHom g hu
    have hψ : ∀ a, ψ (algebraMap A V a) = φ a := fun a => by simp [ψ]
    have psi_eq_aeval : ∀ l, ψ (pt l) = x'.1 l := fun l => by
      show ψ (algebraMap A V _) = _
      rw [hψ, hφ, aeval_X]
    have hw' : ψ w * x'.1 c = 1 := by rw [← psi_eq_aeval c, ← map_mul, hw, map_one]
    refine ⟨ψ, fun l => ⟨psi_eq_aeval l, ?_⟩⟩
    show ψ (w * pt l) = y'.1 l
    rw [map_mul, psi_eq_aeval, hxy l]
    linear_combination (y'.1 l) * hw'

include hT hσ in
private theorem difference_is_unit_product {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] (x : specialized_aeval_points ρ b R)
    (y : specialized_aeval_points ρ c R) (hxy : ∀ l, x.1 l = x.1 c * y.1 l) :
    ∃ s : Fin t → Rˣ, σ b R x - σ c R y = E.normalized_weyl_element (.ofMul s) := by
  obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT b) x.2.1 x.2.2
  have hu : y.1 b * x.1 c = 1 := by rw [mul_comm, ← hxy, x.2.1]
  have hPc : T.extended_graph_type P c y.1 := by
    have h := T.smul (hT c) hP hu
    convert h using 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, hxy l, ← mul_assoc, hu, one_mul]
  have h0 : E.proj (σ b R x - σ c R y) = 0 := by
    rw [map_sub, T.ext (hσ b R x) hP, T.ext (hσ c R y) hPc, sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 h0
  exact ⟨s.toMul, hs.symm⟩

include is_unit_preserved_under_ring_map in
private theorem unit_product_commutes_with_algebra_map {b c : Fin (r + 1)} {V R : Type} [CommRing V] [Algebra k V] [CommRing R]
    [Algebra k R] (ψ : V →ₐ[k] R) (x : specialized_aeval_points ρ b V) (y : specialized_aeval_points ρ c V) (x' : specialized_aeval_points ρ b R)
    (y' : specialized_aeval_points ρ c R) (hx : ∀ l, x'.1 l = ψ (x.1 l)) (hy : ∀ l, y'.1 l = ψ (y.1 l)) (s : Fin t → Vˣ)
    (s' : Fin t → Rˣ) (hs : σ b V x - σ c V y = E.normalized_weyl_element (.ofMul s))
    (hs' : σ b R x' - σ c R y' = E.normalized_weyl_element (.ofMul s')) (ε : Option (Fin t × Bool)) :
    eval_unit_option s' ε = ψ (eval_unit_option s ε) := by
  have h : E.normalized_weyl_element (.ofMul s') = E.map ψ (E.normalized_weyl_element (.ofMul s)) := by
    rw [← hs', ← hs, map_sub, is_unit_preserved_under_ring_map b V R ψ x x' hx, is_unit_preserved_under_ring_map c V R ψ y y' hy]
  rw [E.functor_lift] at h
  obtain rfl := Additive.ofMul.injective (E.injective_weyl_element h)
  exact eval_unit_option_map (ψ : V →+* R) s ε

include hT hσ is_unit_preserved_under_ring_map in
private theorem polynomial_representing_unit_product (b c : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ (n : ℕ) (A : MvPolynomial (Fin (r + 1)) k), ∀ (R : Type) [CommRing R] [Algebra k R] (x : specialized_aeval_points ρ b R)
      (y : specialized_aeval_points ρ c R), (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ,
      σ b R x - σ c R y = E.normalized_weyl_element (.ofMul s) → aeval x.1 A = x.1 c ^ n * eval_unit_option s ε := by
  obtain ⟨V, _, _, a2_2, evaluate_y_over_D, hrel, hnum, hlift⟩ := lift_poly_to_extended_vars hT b c
  obtain ⟨product_cardinality_term, integrality_under_hasse_derivative_property⟩ := difference_is_unit_product hT σ hσ a2_2 evaluate_y_over_D hrel
  obtain ⟨A, n, hA⟩ := hnum (eval_unit_option product_cardinality_term ε)
  refine ⟨n, A, fun R _ _ x y hxy s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x y hxy
  rw [unit_product_commutes_with_algebra_map σ is_unit_preserved_under_ring_map ψ a2_2 evaluate_y_over_D x y (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) product_cardinality_term s integrality_under_hasse_derivative_property hs ε,
    ← (hψ c).1, ← map_pow, ← map_mul, ← hA, comp_aeval_apply]
  exact congrArg (fun f => aeval f A) (funext fun l => (hψ l).1.symm)

include hT hσ is_unit_preserved_under_ring_map in
private theorem transitivity_of_unit_product_relations (N₁ : ℕ)
    (A : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k)
    (hA : ∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : specialized_aeval_points ρ b R) (y : specialized_aeval_points ρ c R),
      (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.normalized_weyl_element (.ofMul s) →
      aeval x.1 (A b c ε) = x.1 c ^ N₁ * eval_unit_option s ε)
    (b b' b'' : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : specialized_aeval_points ρ b R) (x' : specialized_aeval_points ρ b' R),
      (∀ l, x.1 l = x.1 b' * x'.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ b' R x' = E.normalized_weyl_element (.ofMul s) →
      x.1 b'' ^ m * (aeval x.1 (A b b'' ε) - x.1 b' ^ N₁ * aeval x'.1 (A b' b'' ε) * eval_unit_option s ε) = 0 := by
  obtain ⟨V, _, _, a2_2, evaluate_y_over_D, hrel, -, hlift⟩ := lift_poly_to_extended_vars hT b b'
  obtain ⟨product_cardinality_term, integrality_under_hasse_derivative_property⟩ := difference_is_unit_product hT σ hσ a2_2 evaluate_y_over_D hrel
  let W := Localization.Away (a2_2.1 b'')
  let φ : V →ₐ[k] W := IsScalarTower.toAlgHom k V W
  have h_rho_prop : ∀ {c : Fin (r + 1)} (z : specialized_aeval_points ρ c V),
      (fun l => φ (z.1 l)) c = 1 ∧ ∀ i, aeval (fun l => φ (z.1 l)) (ρ i) = 0 := fun z =>
    ⟨by simp [z.2.1], fun i => by rw [← comp_aeval_apply, z.2.2 i, map_zero]⟩
  let w : specialized_aeval_points ρ b W := ⟨fun l => φ (a2_2.1 l), h_rho_prop a2_2⟩
  let w' : specialized_aeval_points ρ b' W := ⟨fun l => φ (evaluate_y_over_D.1 l), h_rho_prop evaluate_y_over_D⟩
  let gi : W := IsLocalization.Away.invSelf (a2_2.1 b'')
  have hgi : gi * w.1 b'' = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  let z : specialized_aeval_points ρ b'' W := ⟨fun l => gi * w.1 l, scaling_preserves_aeval_vanishing hT w.2 hgi⟩
  have aeval_identity : ∀ l, w.1 l = w.1 b' * w'.1 l := fun l => by
    show φ _ = φ _ * φ _
    rw [← map_mul, ← hrel]
  have hwz : ∀ l, w.1 l = w.1 b'' * z.1 l := fun l => by
    show w.1 l = w.1 b'' * (gi * w.1 l)
    rw [← mul_assoc, mul_comm (w.1 b''), hgi, one_mul]
  have h_w_prime_eq : ∀ l, w'.1 l = w'.1 b'' * z.1 l := fun l => by
    show w'.1 l = w'.1 b'' * (gi * w.1 l)
    linear_combination (-(w'.1 b'') * gi) * aeval_identity l + (gi * w'.1 l) * aeval_identity b'' - (w'.1 l) * hgi
  obtain ⟨t₁, ht₁⟩ := difference_is_unit_product hT σ hσ w z hwz
  obtain ⟨t₂, ht₂⟩ := difference_is_unit_product hT σ hσ w' z h_w_prime_eq
  let sigma_mem_W_iff : Fin t → Wˣ := fun j => Units.map (φ : V →* W) (product_cardinality_term j)
  have h_log_sum_bound_2 : σ b W w - σ b' W w' = E.normalized_weyl_element (.ofMul sigma_mem_W_iff) := by
    have h : σ b W w - σ b' W w' = E.map φ (E.normalized_weyl_element (.ofMul product_cardinality_term)) := by
      rw [← integrality_under_hasse_derivative_property, map_sub, is_unit_preserved_under_ring_map b V W φ a2_2 w (fun l => rfl), is_unit_preserved_under_ring_map b' V W φ evaluate_y_over_D w' (fun l => rfl)]
    rw [h, E.functor_lift]
  have ht : t₁ = sigma_mem_W_iff * t₂ := by
    apply Additive.ofMul.injective
    apply E.injective_weyl_element
    rw [← ht₁, ofMul_mul, map_add, ← h_log_sum_bound_2, ← ht₂, sub_add_sub_cancel]
  have house_zero_eq_zero_house_function_and_theta_polynomials : algebraMap V W (aeval a2_2.1 (A b b'' ε) - a2_2.1 b' ^ N₁ * aeval evaluate_y_over_D.1 (A b' b'' ε) * eval_unit_option product_cardinality_term ε)
      = 0 := by
    have e1 := hA b b'' ε W w z hwz t₁ ht₁
    have e2 := hA b' b'' ε W w' z h_w_prime_eq t₂ ht₂
    have bounded_rational_projection_from_linear_map : φ (eval_unit_option product_cardinality_term ε) = eval_unit_option sigma_mem_W_iff ε := (eval_unit_option_map (φ : V →+* W) product_cardinality_term ε).symm
    change φ _ = 0
    rw [map_sub, map_mul, map_mul, map_pow, comp_aeval_apply, comp_aeval_apply, bounded_rational_projection_from_linear_map]
    change aeval w.1 _ - w.1 b' ^ N₁ * aeval w'.1 _ * _ = 0
    rw [e1, e2, ht, eval_unit_option_mul, aeval_identity b'']
    ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (a2_2.1 b'')) W _).1 house_zero_eq_zero_house_function_and_theta_polynomials
  refine ⟨m, fun R _ _ x x' hxx' s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x x' hxx'
  have hx : x.1 = fun l => ψ (a2_2.1 l) := funext fun l => (hψ l).1.symm
  have hx' : x'.1 = fun l => ψ (evaluate_y_over_D.1 l) := funext fun l => (hψ l).2.symm
  have h := congrArg ψ hm
  rw [map_zero] at h
  simp only [map_mul, map_sub, map_pow, comp_aeval_apply] at h
  rw [unit_product_commutes_with_algebra_map σ is_unit_preserved_under_ring_map ψ a2_2 evaluate_y_over_D x x' (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) product_cardinality_term s integrality_under_hasse_derivative_property hs ε, hx, hx']
  exact h

end Universal

variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t}

theorem chart_transition_jacobian_nonempty (hT : ∀ j, T.chart_covering_bijection j) (hE : E.universal_mapping_property_condition) : Nonempty E.auxiliary_structure_neighborhood_homogeneous_units := by
  choose σ hσ is_unit_preserved_under_ring_map using hE
  choose n A hA using fun b c ε => polynomial_representing_unit_product hT σ hσ is_unit_preserved_under_ring_map b c ε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ b c ε, n b c ε ≤ N₁ :=
    ⟨Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) => n q.1 q.2.1 q.2.2,
      fun b c ε => Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        n q.1 q.2.1 q.2.2) (Finset.mem_univ (b, c, ε))⟩
  obtain ⟨A', hA', h_decode_nonzero⟩ : ∃ A' : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k,
      (∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : specialized_aeval_points ρ b R) (y : specialized_aeval_points ρ c R),
        (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.normalized_weyl_element (.ofMul s) →
        aeval x.1 (A' b c ε) = x.1 c ^ N₁ * eval_unit_option s ε) ∧ ∀ b c, A' b c none = X c ^ N₁ := by
    refine ⟨fun b c ε => ε.elim (X c ^ N₁) fun e => X c ^ (N₁ - n b c (some e)) * A b c (some e),
      fun b c ε R _ _ x y hxy s hs => ?_, fun b c => rfl⟩
    rcases ε with _ | e
    · simp
    · show aeval x.1 (X c ^ (N₁ - n b c (some e)) * A b c (some e)) = _
      rw [map_mul, map_pow, aeval_X, hA b c (some e) R x y hxy s hs, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hN₁ b c (some e))]
  choose m hm using fun b b' b'' ε => transitivity_of_unit_product_relations hT σ hσ is_unit_preserved_under_ring_map N₁ A' hA' b b' b'' ε
  obtain ⟨M, hM, m_le_threshold⟩ : ∃ M, M ≠ 0 ∧ ∀ b b' b'' ε, m b b' b'' ε ≤ M :=
    ⟨(Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
      m q.1 q.2.1 q.2.2.1 q.2.2.2) + 1, Nat.succ_ne_zero _, fun b b' b'' ε =>
      (Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        m q.1 q.2.1 q.2.2.1 q.2.2.2) (Finset.mem_univ (b, b', b'', ε))).trans (Nat.le_succ _)⟩
  refine ⟨{
    sec := σ
    shift_le_proj := hσ
    phi_sec_eq_id := is_unit_preserved_under_ring_map
    N := N₁ + M
    H := fun b c ε => X c ^ M * A' b c ε
    h_none_eq_x_pow := fun b c => ?_
    shift_le_implies := ?_
    h_valuation_property := ?_
    shift_le_zero := ?_ }⟩
  · rw [h_decode_nonzero, ← pow_add, Nat.add_comm M N₁]
  · intro b R _ _ Q x hx ε
    have hxx : ∀ l, x l = x b * x l := fun l => by rw [(T.valuation_condition_equiv_invariance hx).1, one_mul]
    obtain ⟨s, hs⟩ := difference_is_unit_product hT σ hσ ⟨x, T.valuation_condition_equiv_invariance hx⟩ ⟨x, T.valuation_condition_equiv_invariance hx⟩ hxx
    have hs1 : s = 1 := by
      apply Additive.ofMul.injective
      apply E.injective_weyl_element
      rw [← hs, sub_self, ofMul_one, map_zero]
    have e := hA' b b ε R ⟨x, T.valuation_condition_equiv_invariance hx⟩ ⟨x, T.valuation_condition_equiv_invariance hx⟩ hxx s hs
    dsimp only at e
    rw [map_mul, map_pow, aeval_X, e, hs1, unit_product_at_none, (T.valuation_condition_equiv_invariance hx).1]
    simp
  · intro b b' R _ _ Q x x' hx hx' s hs b'' ε
    have hxx : ∀ l, x l = x b' * x' l := fun l => congrFun (T.shift_le_eq_smul hx hx') l
    have e := hm b b' b'' ε R ⟨x, T.valuation_condition_equiv_invariance hx⟩ ⟨x', T.valuation_condition_equiv_invariance hx'⟩ hxx s hs
    dsimp only at e
    have e' : x b'' ^ M * (aeval x (A' b b'' ε) - x b' ^ N₁ * aeval x' (A' b' b'' ε) * eval_unit_option s ε) = 0 := by
      rw [← Nat.sub_add_cancel (m_le_threshold b b' b'' ε), pow_add, mul_assoc, e, mul_zero]
    simp only [map_mul, map_pow, aeval_X]
    rw [hxx b''] at e' ⊢
    linear_combination e'
  · intro b c L _ _ Q x hx hc ε
    simp only [map_mul, map_pow, aeval_X, hc, zero_pow hM, zero_mul]

end functor_with_localization_lift
end valuation_height_bounds_4.derivation_height_main
