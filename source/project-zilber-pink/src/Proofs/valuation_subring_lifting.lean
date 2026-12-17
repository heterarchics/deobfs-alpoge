import Proofs.unipotent_weight_pairing
import Proofs.iwasawa_decomposition
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing
variable {ρ : Fin l → ℤ} {Λ : lie_algebra_basis_structure l} {S : Set (Fin l → ℤ)} {g g' t u : sq_matrix n R} {y h d : vec_2 n R}

theorem toZModPow_injective {B L K : Type} [CommRing B] [Field L] [Field K] (ψ : B →+* L) (s : Function.Surjective ψ) (β : B →+* K)
    (i : Function.Injective β) : ∃ (O : ValuationSubring K) (β' : B →+* O) (lam : L →+* ResidueField O),
      (∀ b, (β' b : K) = β b) ∧ ∀ b, lam (ψ b) = residue O (β' b) := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker ψ).map β.rangeRestrict) fun e => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := (Ideal.mem_map_iff_of_surjective _ β.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 e)
    obtain rfl := i ((congrArg Subtype.val k_leq_R_bound).trans (map_one β).symm)
    exact one_ne_zero ((map_one ψ).symm.trans bound_iterated)
  exact ⟨O, β.codRestrict O fun b => h1 ⟨b, rfl⟩, ψ.liftOfSurjective s ⟨(residue O).comp (β.codRestrict O fun b => h1 ⟨b, rfl⟩), fun b e =>
    (residue_eq_zero_iff _).2 (O.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ e, rfl⟩))⟩, fun _ => rfl,
    fun b => ψ.liftOfRightInverse_comp_apply _ _ _ b⟩
theorem matrix_factorization_in_valuation {K : Type} [Field K] {O : ValuationSubring K} (δ : graded_hopf_algebra_structure H O) {g : sq_matrix n K} (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ 1, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ (⊤ : Subring O), O.subtype.mapMatrix k = t * u * g := by
  obtain ⟨u, a, t, b, _, c, rfl⟩ := differential_order.graded_hopf_algebra_structure.Iwasawa_decomposition (O := O) δ (differential_order.all_ones_satisfies_weight_condition δ.constant_direction_field) hg
  obtain ⟨k, matrix_right_inverse, rfl⟩ := differential_order.G_over_A_lifts_to_top (A := O.toSubring) δ.two c
  obtain ⟨u', u1, -, double_submodule_via_product⟩ := (δ.map O.subtype).U_has_inverses a
  obtain ⟨t', t1, -, t2⟩ := T_has_inverses b
  exact ⟨u', u1, t', t1, k, matrix_right_inverse, by rw [← mul_assoc, differential_order.product_of_inverses t2 double_submodule_via_product, one_mul]; rfl⟩
theorem finite_subring_generation (hg : g ∈ G H Λ ⊤) : ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A := by
  classical
  exact differential_order.induction_on_G (P := fun g => ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A)
    (fun u _ => ⟨Finset.univ.image (fun k => (u k).1) ∪ Finset.univ.image fun k => (u k)⁻¹.1, fun A e =>
      torus_in_group_G (differential_order.mem_torus_iff_diagonal.2 ⟨u, fun k => ⟨e (by simp), e (by simp)⟩, rfl⟩)⟩) (fun i a b c _ => ⟨{c}, fun A e => root_elem_in_group_G a b (e (by simp))⟩)
    (fun a b ⟨s, c⟩ ⟨t, d⟩ => ⟨s ∪ t, fun A e => mul_mem (c A fun _ f => e (by simp [f])) (d A fun _ f => e (by simp [f]))⟩) hg
theorem pointwise_algebraic_independence_and_height_bound (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q)⟩
theorem spec {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] (lam : k →+* κ) (h2 : IsUnit (2 : k)) {g : sq_matrix n κ} (hg : g ∈ G H Λ ⊤) (z : κ) :
    ∃ (A : Subring κ) (c : k →+* A) (χ : A →+* k), A.subtype.comp c = lam ∧ χ.comp c = .id k ∧ z ∈ A ∧
      ∃ g₀ ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix g₀ := by
  classical
  obtain ⟨s, hs⟩ := finite_subring_generation hg
  let _ := lam.toAlgebra
  let B := Algebra.adjoin k (↑(insert z s) : Set κ)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨χ⟩ := pointwise_algebraic_independence_and_height_bound k B
  exact ⟨B.toSubring, algebraMap k B, χ.toRingHom, rfl, RingHom.ext χ.commutes, Algebra.subset_adjoin (by simp),
    differential_order.G_over_A_lifts_to_top (map_ofNat (algebraMap k B) 2 ▸ h2.map (algebraMap k B) : IsUnit (2 : B)) (hs _ fun _ a => Algebra.subset_adjoin (by simp [a]))⟩
open PowerSeries in
theorem iterate_mem_iff_path (k : Type) [Field k] : ∃ (F : Type) (_ : Field F) (ι : k⟦X⟧ →+* F) (O : ValuationSubring F) (B : Subring k⟦X⟧) (j : B →+* O)
    (c : k →+* B) (s : B), O.subtype.comp j = ι.comp B.subtype ∧ B.subtype.comp c = C ∧ s.1 = X ∧ residue O (j s) = 1 ∧
      ∀ r : B, IsUnit (constantCoeff r.1) → IsUnit (residue O (j r)) → IsUnit r := by
  have i := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  obtain ⟨O, β, lam, h1, h2⟩ := toZModPow_injective (Polynomial.evalRingHom (1 : k)) (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    ((algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom) (i.comp (Polynomial.coe_injective k))
  have m : ∀ p : Polynomial k, (p : k⟦X⟧) ∈ O.toSubring.comap (algebraMap _ _) := fun p => (h1 p ▸ (β p).2 : _ ∈ O)
  refine ⟨_, _, algebraMap _ _, O, O.toSubring.comap (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)), ((algebraMap k⟦X⟧ _).comp (Subring.subtype _)).codRestrict O
    fun r => Subring.mem_comap.1 r.2,
    (C : k →+* k⟦X⟧).codRestrict _ fun a => Polynomial.coe_C a ▸ m _, ⟨_, m Polynomial.X⟩, rfl, rfl, Polynomial.coe_X,
    (congrArg _ (Subtype.ext (h1 _).symm)).trans ((h2 _).symm.trans (by simp)), fun r a b => ?_⟩
  obtain ⟨p, hp⟩ := (isUnit_iff_constantCoeff.2 a).exists_right_inv
  obtain ⟨q, hq⟩ := (isUnit_of_map_unit _ _ b).exists_left_inv
  have : (q : FractionRing k⟦X⟧) = algebraMap _ _ p :=
    left_inv_eq_right_inv (a := algebraMap k⟦X⟧ _ r.1) (congrArg Subtype.val hq) (by rw [← map_mul, hp, map_one])
  exact IsUnit.of_mul_eq_one ⟨p, Subring.mem_comap.2 (this ▸ q.2)⟩ (Subtype.ext hp)
theorem local_ring_matrix_factorization {B k₀ k₁ : Type} [CommRing B] [CommRing k₀] [CommRing k₁] (c : R →+* B) (e₀ : B →+* k₀) (e₁ : B →+* k₁) {s : B}
    (h0 : e₀ s = 0) (h1 : e₁ s = 1) (hu : ∀ r, IsUnit (e₀ r) → IsUnit (e₁ r) → IsUnit r) (h2 : IsUnit (2 : R)) (hg : g ∈ G H Λ ⊤) :
    ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g := by
  have t2 : IsUnit (2 : B) := map_ofNat c 2 ▸ h2.map c
  let M : Submonoid (sq_matrix n R) := ⟨⟨{g | ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g},
    fun ⟨_, a, b, d⟩ ⟨_, a', b', d'⟩ => ⟨_, mul_mem a a', by rw [map_mul, b, b', one_mul], by rw [map_mul, map_mul, d, d']⟩⟩,
    1, one_mem _, map_one _, by rw [map_one, map_one]⟩
  refine (sup_le (t_upper_bound fun ν u _ _ => ?_) (upper_monotone_in_level fun i a b z _ => ⟨_, root_elem_in_group_G a b (a := s * c z) trivial, ?_, ?_⟩) : _ ≤ M) hg
  · obtain ⟨v, boolean_component_weight⟩ := hu (1 + s * (c u - 1)) (by simp [h0]) (by simpa [h1] using (u.isUnit.map c).map e₁)
    exact ⟨_, torus_in_group_G (unit_action_in_T ν (u := v) trivial trivial), by rw [phi_map_matrix_commutes, ← one_in_span (H := H) ν]; exact congrArg _ (Units.ext (by simp [boolean_component_weight, h0])),
      by rw [phi_map_matrix_commutes, phi_map_matrix_commutes]; exact congrArg _ (Units.ext (by simp [boolean_component_weight, h1]))⟩
  · rw [map_x_component _ t2, map_mul, h0, zero_mul, x_at_zero_is_one]
  · rw [map_x_component _ t2, map_x_component _ h2, map_mul, h1, one_mul]; rfl
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_matrix_mul_vec_commute (g : sq_matrix n R) (y : vec_2 n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) := funext fun i => (φ.map_mulVec g y i).symm
theorem map_preserves_algebraic_group_decomposition_2 (a : y ∈ vanishing_submodule_algebraic_group_decomposition H R S) : φ ∘ y ∈ vanishing_submodule_algebraic_group_decomposition H R' S := fun i b => by simp [a i b]
theorem reflect_injective_algebraic_group_decomposition_2 (i : Function.Injective φ) (a : φ ∘ y ∈ vanishing_submodule_algebraic_group_decomposition H R' S) : y ∈ vanishing_submodule_algebraic_group_decomposition H R S := fun j b => i ((a j b).trans (map_zero φ).symm)
theorem map_ad_map (y : vec_2 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' (φ ∘ y) := by ext; simp [ad, Matrix.sum_apply]
theorem weight_scaled_matrix_map_ring_hom (a : g ∈ approx_condition_A H R S) : φ.mapMatrix g ∈ approx_condition_A H R' S := fun i j b => by simp [a i j b]
theorem reflect_injective_algebraic_group_decomposition_3 (i : Function.Injective φ) (a : φ.mapMatrix g ∈ approx_condition_A H R' S) : g ∈ approx_condition_A H R S :=
  fun p q b => i ((a p q b).trans (map_zero φ).symm)
variable (H) in
def eventual_bound_exists (k g : sq_matrix n R) : Prop := ∃ k', k * k' = 1 ∧ k * g * k' ∈ approx_condition_A H R (differential_matrix_data (l := l) 1)
theorem eventual_bound_exists.map (a : eventual_bound_exists H t g) : eventual_bound_exists H (φ.mapMatrix t) (φ.mapMatrix g) :=
  let ⟨k, b, c⟩ := a; ⟨φ.mapMatrix k, by rw [← map_mul, b, map_one], by rw [← map_mul, ← map_mul]; exact weight_scaled_matrix_map_ring_hom φ c⟩
theorem eventual_bound_exists.preimage_2 (i : Function.Injective φ) (e : t * u = 1) (a : eventual_bound_exists H (φ.mapMatrix t) (φ.mapMatrix g)) : eventual_bound_exists H t g :=
  let ⟨k, b, c⟩ := a
  ⟨u, e, reflect_injective_algebraic_group_decomposition_3 φ i (by rwa [map_mul, map_mul, right_inv_eq_right_inv (by rw [← map_mul, e, map_one] : _ * φ.mapMatrix u = 1) b])⟩
end
theorem unit_separated_ring.opaque_theorem_with_five_hypotheses [IsLocalRing R] (γ : unit_separated_ring H R) (δ : graded_hopf_algebra_structure H R) (hg : g ∈ G H Λ ⊤) (e : g ∈ approx_condition_A H R (differential_matrix_data (l := l) 1)) : ∃ t ∈ T H ⊤, ∃ u ∈ p_adic_field_data H Λ ⊤ 1, g = t * u := by
  obtain ⟨u, a, v, b, m, c, rfl⟩ := γ.at_2 δ hg (lead_unit_from_inverse_and_weight (γ.G_has_inverses hg).choose_spec.2.1 (Or.inr (nonneg_stabilizer_decomposition e).2))
  replace c := differential_order.mem_G_implies_mem_T (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) c
  obtain ⟨v', v1, v2, -⟩ := γ.U_has_inverses b
  obtain ⟨m', m1, double_poly_map, -⟩ := T_has_inverses c
  have := weight_support_mul e (weight_support_mul (γ.mem_unipotent_of_mem_congruous v1) (torus_le_unipotent_submonoid (differential_matrix_data (l := l) 1) m1).2 fun _ a _ b => add_mem a b) fun _ a _ b => add_mem a b
  rw [mul_assoc u, mul_assoc u, differential_order.product_of_inverses double_poly_map v2, mul_one] at this
  exact ⟨m, c, v, b, by rw [γ.trivial_intersection a (by rwa [neg_neg]), one_mul]⟩
theorem hypothesis_structure_nonzero_weights.diagonal_conjugation_decomposition (γ : hypothesis_structure_nonzero_weights H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ vanishing_submodule_algebraic_group_decomposition H R {0}) (hy : y - h ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ρ 0)) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ ρ, ∃ z ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y = h + z := by
  have : ∀ k, ∃ u ∈ p_adic_field_data H Λ ⊤ ρ, ∃ z ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y - (h + z) ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 0, zero_mem _, fun _ _ => rfl, by rwa [one_mulVec, add_zero]⟩
    | succ k ih =>
      obtain ⟨u, u1, z, integer_matrix_one, total_scale, double_submodule_via_product⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + z + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at double_submodule_via_product
      have w_is_grade_zero : w ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ρ 0) := fun a b => double_submodule_via_product a fun c => b ⟨c.1, (Int.natCast_nonneg k).trans_lt c.2⟩
      have e0 : (fun a => Ring.inverse (d a) * w a) ∈ vanishing_submodule_algebraic_group_decomposition H R (tower_10_pow_100 Λ ρ k) := fun a b => mul_eq_zero_of_right _ (double_submodule_via_product a b)
      obtain ⟨t, t1, t2⟩ := γ.exists_unipotent_decomposition_step e0
      refine ⟨_, mul_mem t1 u1, z + (w - diagonal d *ᵥ fun a => Ring.inverse (d a) * w a), fun a b => by simp [mulVec_diagonal, integer_matrix_one a b, w_is_grade_zero a b],
        fun a b => by simp [mulVec_diagonal, total_scale a b, Ring.mul_inverse_cancel_left _ _ b], ?_⟩
      convert add_mem (mulVec_composite_vanishing t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (mulVec_composite_vanishing (add_mem (mem_filter_decreasing t2 k.le_succ) (ad_vanishing_in_weight_support e0)) (add_mem integer_matrix_one w_is_grade_zero) fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ tower_10_pow_100 Λ ρ (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_add_cancel, sub_mulVec _ (ad _ _ _), ad_antisymmetric_simultaneous_diagonalization_lie, hd]
      simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ρ).toNat
  obtain ⟨u, a, z, b, c, e⟩ := this k
  exact ⟨u, a, z, b, c, sub_eq_zero.1 (funext fun b => e b fun c => by have := c.2; have := hk b; omega)⟩
theorem hypothesis_structure_nonzero_weights.commuting_element_in_normalizer_exists {k : Type} [Field k] (γ : hypothesis_structure_nonzero_weights H k) {t u : sq_matrix n k} (ht : t ∈ T H ⊤) (hu : u ∈ p_adic_field_data H Λ ⊤ ρ) :
    ∃ v ∈ p_adic_field_data H Λ ⊤ ρ, ∃ u' ∈ p_adic_field_data H Λ ⊤ ρ, v * (t * u) = t * u' * v ∧ t * u' = u' * t := by
  obtain ⟨t', t1, t2, sum_bounded_by_next_growth⟩ := T_has_inverses ht
  obtain ⟨z, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 t1
  let Λ' : lie_algebra_basis_structure l := Λ ⊓ (AddMonoidHom.mk' (fun v => Additive.ofMul (differential_order.prod_pow_units z v)) fun a b => congrArg _ (differential_order.prod_pow_units_add z a b)).ker
  have cm : ∀ e ∈ p_adic_field_data H Λ' ⊤ ρ, t * e = e * t := fun e a => by
    have : differential_order.diagonal_torus_element_root_group_frobenius H z * e = e * differential_order.diagonal_torus_element_root_group_frobenius H z := Matrix.ext fun p q => by
      rw [differential_order.diagonal_torus_element_root_group_frobenius, diagonal_mul, mul_diagonal, mul_comm]
      exact (em (H.wt p - H.wt q ∈ Λ')).elim (fun c => by rw [← sub_add_cancel (H.wt p) (H.wt q), differential_order.prod_pow_units_add, show differential_order.prod_pow_units z _ = 1 from c.2, one_mul])
        fun c => by rw [(γ.group_G_le_weight_submonoid (mem_G_of_mem_G_prime a)).2 p q c, zero_mul, zero_mul]
    rw [← mul_one (t * e), ← sum_bounded_by_next_growth, mul_assoc, ← mul_assoc e, ← this, ← mul_assoc, ← mul_assoc, t2, one_mul]
  have le : p_adic_field_data H Λ' (⊤ : Subring k) ρ ≤ p_adic_field_data H Λ ⊤ ρ := unipotent_weight_subset fun _ _ a => ⟨a.1.1, a.2⟩
  have : ∀ j, ∃ v ∈ p_adic_field_data H Λ ⊤ ρ, ∃ u₁ ∈ p_adic_field_data H Λ ⊤ ρ, ∃ u₀ ∈ p_adic_field_data H Λ' ⊤ ρ, v * (t * u) = t * u₁ * v ∧ u₁ - u₀ ∈ approx_condition_A H k (tower_10_pow_100 Λ ρ j) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, u, hu, 1, one_mem _, by simp, (γ.up_positive_definite_criterion.1 hu).2⟩
    | succ j ih =>
      obtain ⟨v, v1, p, p1, q, q_bracket_bound, e, f⟩ := ih
      have L : ∀ {a b y}, b ∈ p_adic_field_data H Λ ⊤ ρ → y ∈ vanishing_submodule_algebraic_group_decomposition H k (tower_10_pow_100 Λ ρ j) → a - 1 - ad H.L k y ∈ approx_condition_A H k (tower_10_pow_100 Λ ρ (j + 1)) →
          a * b - b - ad H.L k y ∈ approx_condition_A H k (tower_10_pow_100 Λ ρ (j + 1)) ∧ b * a - b - ad H.L k y ∈ approx_condition_A H k (tower_10_pow_100 Λ ρ (j + 1)) := fun {a b y} h1 h2 h3 => by
        have h4 := add_mem (mem_filter_decreasing h3 j.le_succ) (ad_vanishing_in_weight_support h2)
        exact ⟨by convert add_mem h3 (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition (differential_order.cone_closed_under_addition_root_group_frobenius Λ) h4 (γ.up_positive_definite_criterion.1 h1).2) (by omega)) using 1; noncomm_ring,
          by convert add_mem h3 (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition (differential_order.cone_closed_under_addition_root_group_frobenius Λ) (γ.up_positive_definite_criterion.1 h1).2 h4) (by omega)) using 1; noncomm_ring⟩
      obtain ⟨q', pm_identity, ev_negation_identity, four_arg_typed_product⟩ := γ.U_has_inverses (le q_bracket_bound)
      obtain ⟨y, one_le_y_x, y2⟩ := filtered_weight_support_decomposition γ (M := q' * p - 1) (by rw [add_sub_cancel]; exact (γ.up_positive_definite_criterion.1 (mul_mem pm_identity p1)).1) (by
        convert add_mem f (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition (differential_order.cone_closed_under_addition_root_group_frobenius Λ) (γ.up_positive_definite_criterion.1 pm_identity).2 f) (by omega)) using 1
        rw [sub_mul, one_mul, add_sub_cancel, mul_sub, four_arg_typed_product])
      replace one_le_y_x : y ∈ vanishing_submodule_algebraic_group_decomposition H k (tower_10_pow_100 Λ ρ j) := fun _ => γ.support_function_set one_le_y_x
      obtain ⟨y₀, a1, a2, a3⟩ := nearest_vanishing_decomp (H := H) Λ' y
      obtain ⟨r, r1, r2⟩ := γ.exists_unipotent_decomposition_step (Λ := Λ') (ν := ρ) (k := j) (y := y₀) fun a b =>
        (em (H.wt a ∈ Λ')).elim (fun c => a3 _ one_le_y_x a fun s => b ⟨c, s.2⟩) (a1 a)
      have h_eta_ne_one : (fun a => ((differential_order.prod_pow_units z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) ∈ vanishing_submodule_algebraic_group_decomposition H k (tower_10_pow_100 Λ ρ j) := fun a b =>
        mul_eq_zero_of_right _ (sub_mem (a3 _ one_le_y_x) one_le_y_x a b)
      have choose_property_2 : differential_order.diagonal_torus_element_root_group_frobenius H z *ᵥ (fun a => ((differential_order.prod_pow_units z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) =
          (fun a => ((differential_order.prod_pow_units z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) + (y₀ - y) := funext fun a => by
        rw [differential_order.diagonal_torus_element_root_group_frobenius, mulVec_diagonal, Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_one_mul]
        by_cases c : (y₀ - y) a = 0
        · rw [c, mul_zero, mul_zero]
        exact mul_inv_cancel_left₀ (fun s => c (a2 a (not_not.2 ⟨by_contra fun b => c (sub_mem (a3 _ one_le_y_x) one_le_y_x a fun s => b s.1),
          (Units.ext (sub_eq_zero.1 s) : differential_order.prod_pow_units z _ = 1)⟩))) _
      generalize (fun a => ((differential_order.prod_pow_units z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) = η at h_eta_ne_one choose_property_2
      obtain ⟨s, s1, s2⟩ := γ.exists_unipotent_decomposition_step h_eta_ne_one
      obtain ⟨s', cancellation_mod_three, -, existence_bound_nat_param⟩ := γ.U_has_inverses s1
      have w_of_EE_identity := γ.p_adic_norm_formula (Λ' := ⊥) (by simp) (torus_in_group_G t1) (torus_in_group_G ht) sum_bounded_by_next_growth s1
      have n1 := mul_mem (mul_mem w_of_EE_identity p1) cancellation_mod_three
      refine ⟨_, mul_mem s1 v1, _, n1, _, mul_mem q_bracket_bound r1, by
        simp only [mul_assoc, e, ← mul_assoc s', existence_bound_nat_param, ← mul_assoc t (differential_order.diagonal_torus_element_root_group_frobenius H z), t2, one_mul], ?_⟩
      convert sub_mem (add_mem (sub_mem (L (a := differential_order.diagonal_torus_element_root_group_frobenius H z * s * t) p1 (add_mem h_eta_ne_one (sub_mem (a3 _ one_le_y_x) one_le_y_x)) ?_).1 (L n1 h_eta_ne_one s2).2) (L (le q_bracket_bound) one_le_y_x y2).2)
        (L (le q_bracket_bound) (a3 _ one_le_y_x) (weight_support_monotone r2 fun _ a => ⟨a.1.1, a.2⟩)).2 using 1
      · rw [mul_assoc _ s', existence_bound_nat_param, mul_one, ← mul_assoc q, ev_negation_identity, one_mul, ad_additive_adjoint_structure_constants, ad_subtractive_simultaneous_diagonalization_lie]; abel
      rw [← choose_property_2, (differential_order.diagonal_is_weyl_group_element z).ad_linear_expansion sum_bounded_by_next_growth, ← sum_bounded_by_next_growth, ← sub_mul, ← sub_mul, ← mul_sub_one, ← mul_sub]
      exact weight_support_mul (weight_support_mul (torus_le_unipotent_submonoid ⊥ t1).2 s2 (by rintro _ rfl v a; rwa [zero_add])) (torus_le_unipotent_submonoid ⊥ ht).2 (by rintro v a _ rfl; rwa [add_zero])
  obtain ⟨j, hj⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, a, p, b, q, c, e, f⟩ := this j
  obtain rfl : p = q := sub_eq_zero.1 (Matrix.ext fun a b => f a b fun c => c.2.not_ge (Int.toNat_le.1 (hj (a, b))))
  exact ⟨v, a, p, b, e, cm p c⟩
theorem hypothesis_structure_nonzero_weights.element_of_group_in_normalizer [Nontrivial R] (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ cross_ratio_def H R Λ) : g ∈ N H Λ ⊤ :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.vec_single_of_vanishing hj e⟩⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
