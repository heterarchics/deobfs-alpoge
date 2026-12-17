module
public import Proofs.graded_filter_valuation
public import Proofs.witt_jacobian_recursive_coeffs

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.four_distinct_indices

open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_frobenius
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework.V.four_distinct_indices.witt_vector_jacobian_system

section finsupp_weight_filtration

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem jacobian_det_constant_coeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (witt_jacobian_matrix p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem degree_weight_strictly_positive {m : ℕ} (v : Fin s × Fin m) : 0 < coeff_eval_irreducibility_height_bounds p v := by
  unfold coeff_eval_irreducibility_height_bounds
  have := (Fact.out : p.Prime).pos
  positivity

private theorem witt_transform_degree_bound {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (witt_jacobian_matrix p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((pderiv_total_degree_le_polynomial_l1_norm_height l (f i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem algebra_preimage_maps_back {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem algebra_preimage_zero {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebra_preimage_maps_back ⟨0, map_zero _⟩, map_zero])

end finsupp_weight_filtration

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_coefficient_p_adic_valuation_bounds {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (witt_jacobian_matrix p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    recursive_witt_coefficients (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (filter_ideal_mv_poly (negative_support_valuation (FractionRing (MvPolynomial (Fin (t + 1)) K))) (coeff_eval_irreducibility_height_bounds p) 1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      recursive_witt_coefficients (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (filter_ideal_mv_poly (algebraic_valuation (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (witt_jacobian_matrix p f).det)
          (coeff_eval_irreducibility_height_bounds p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      recursive_witt_coefficients (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (filter_ideal_mv_poly (graded_ideal_generator (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (witt_jacobian_matrix p f).det hΔ)
          (coeff_eval_irreducibility_height_bounds p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (witt_jacobian_matrix p f).det with delta_def
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have moller_character_formula : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (mv_poly_ring_witt_verschiebung_filtration F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (mv_poly_ring_witt_verschiebung_filtration F (t + 1) m)).injective p
  set S := mv_poly_ring_witt_verschiebung_filtration F (t + 1) m with hS
  have imag_lower_bound : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have bounded_dep_constant : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (negative_support_valuation F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((witt_jacobian_matrix p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using adjugate_total_degree_bound (witt_jacobian_matrix p f) (witt_transform_degree_bound f hf) i l
  have hinv : ∀ k i l, inverse_jacobian_entry p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((witt_jacobian_matrix p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [inverse_jacobian_entry, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ moller_character_formula, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), variable_selector_graded_filters_and_witt_jacobian (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [variable_selector_graded_filters_and_witt_jacobian, hk, dite_true]
  have pos_power_term : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_divisibility_7 : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (algebraic_valuation (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have h_dvd_pow_eq : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (graded_ideal_generator (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have k_div_r_nonneg : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have h_rat_between : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨iterated_operator_filtration_bound (F := F) p f g hf m _ (graded_valuation_monotone (trivial_valuation_monotone F) _ _)
    (fun r => by rw [imag_lower_bound]; exact constant_in_filtered_subring _ _ (bounded_dep_constant _ le_rfl)) 0 1 0 0
    (fun l => constant_in_filtered_subring _ _ (bounded_dep_constant _ le_rfl))
    (fun k i l => constant_in_filtered_subring _ _ (bounded_dep_constant _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert var_in_filtration_level (negative_support_valuation F) (coeff_eval_irreducibility_height_bounds p) 1 (l, ⟨k, hk⟩) using 2
      simp [coeff_eval_irreducibility_height_bounds])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine iterated_operator_filtration_bound (F := F) p f g hf m _ (graded_valuation_monotone (algebraic_valuation_monotone Δ) _ _)
      (fun r => by
        rw [imag_lower_bound]
        exact constant_in_filtered_subring _ _ (h_divisibility_7 _ (algebraMap K R r) le_rfl (by simp [k_div_r_nonneg])))
      0 2 1 1
      (fun l => constant_in_filtered_subring _ _ (h_divisibility_7 _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => constant_in_filtered_subring _ _ (by
        rw [h_rat_between]
        exact h_divisibility_7 _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine graded_valuation_monotone (algebraic_valuation_monotone Δ) _ _ ?_
          (var_in_filtration_level (algebraic_valuation (L := F) Δ) (coeff_eval_irreducibility_height_bounds p) 0 _)
        have := pos_power_term k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine iterated_operator_filtration_bound (F := F) p f g hf m _ (graded_valuation_monotone (filtration_F_is_monotone Δ hΔ) _ _)
      (fun r => by
        rw [imag_lower_bound]
        exact constant_in_filtered_subring _ _ (h_dvd_pow_eq _ 0 (algebraMap K R r) (by simp [k_div_r_nonneg])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => constant_in_filtered_subring _ _ (h_dvd_pow_eq _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => constant_in_filtered_subring _ _ (h_dvd_pow_eq _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((witt_jacobian_matrix p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((witt_jacobian_matrix p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [pos_power_term k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine graded_valuation_monotone (filtration_F_is_monotone Δ hΔ) _ _ ?_
          (var_in_filtration_level (graded_ideal_generator (L := F) Δ hΔ) (coeff_eval_irreducibility_height_bounds p) 0 _)
        have := pos_power_term k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section h_section_15

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_coefficient_eval_formula {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (witt_jacobian_matrix p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → mv_poly_ring_witt_verschiebung_filtration (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (witt_jacobian_matrix p f).det ^ (2 * coeff_eval_irreducibility_height_bounds p v)) *
        recursive_witt_coefficients (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : tree_truncation_data p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (witt_jacobian_matrix p f).det ^ (2 * coeff_eval_irreducibility_height_bounds p v) * (x v.1).coeff (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_eval_hom_witt_vector_polynomial_idioms p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (witt_jacobian_matrix p f).det with delta_def
  obtain ⟨hι, hgen⟩ := local_ring_instance_setup p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let unit_is_type_valued : Fin (t + 1) × Fin m → U := fun v' =>
    (witt_eval_hom_witt_vector_polynomial_idioms p K (universal_witt_vector_generator p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have h_renamed_mul : rename (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * coeff_eval_irreducibility_height_bounds p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ unit_is_type_valued (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun valuation_extension_property_via_adjoin : Fin (t + 1) × ℕ => (x valuation_extension_property_via_adjoin.1).coeff valuation_extension_property_via_adjoin.2
  have h_embed_prop : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have comp_ring_hom_eq : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun valuation_extension_property_via_adjoin : Fin (t + 1) × ℕ => (x valuation_extension_property_via_adjoin.1).coeff valuation_extension_property_via_adjoin.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, h_embed_prop, aeval_X]
  have hy_component : ∀ v', ψ (unit_is_type_valued v') = (witt_eval_hom_witt_vector_polynomial_idioms p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have is_unit_preserved_under_ring_map := witt_eval_map_commute p ψ (universal_witt_vector_generator p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (universal_witt_vector_generator p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact h_embed_prop l n
    rw [hx] at is_unit_preserved_under_ring_map
    rw [← is_unit_preserved_under_ring_map, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun valuation_extension_property_via_adjoin : Fin (t + 1) × ℕ => (x valuation_extension_property_via_adjoin.1).coeff valuation_extension_property_via_adjoin.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← h_embed_prop, ← map_pow, ← map_mul, h_renamed_mul, ← AlgHom.coe_toRingHom, eval₂_comp_left, comp_ring_hom_eq]
  congr 1
  funext v'
  exact hy_component v'

end h_section_15

theorem wit_coefficient_interpolation_holds_number_field_approximation_and_witt_vectors_3 : wit_coefficient_interpolation := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h_valuation_ring_prop : ∀ (A : Type) [CommRing A] [Algebra K A] (x : tree_truncation_data p (Fin (t + 1)) A),
      (witt_eval_hom_witt_vector_polynomial_idioms p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (witt_jacobian_matrix p f).det := by
    intro A _ _ x
    rw [witt_eval_zero_coeff, jacobian_det_constant_coeff]
  by_cases hΔ : (witt_jacobian_matrix p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [h_valuation_ring_prop, hΔ, map_zero, zero_pow (by have := degree_weight_strictly_positive (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (witt_jacobian_matrix p f).det with delta_def
  set d : F := algebraMap R F Δ with hd
  have pos_power_term : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := det_totalDegree_bound (witt_jacobian_matrix p f) (fun _ => g) (witt_transform_degree_bound f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have h_span_2 : ∀ v : Fin (t + 1) × Fin m,
      ((coeff_eval_irreducibility_height_bounds p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := fun v => by
    simp [coeff_eval_irreducibility_height_bounds]
  let ξ : Fin (t + 1) × Fin m → mv_poly_ring_witt_verschiebung_filtration F (t + 1) m := fun v => recursive_witt_coefficients (F := F) p f m v.2 v.1
  let index_map_x : Fin (t + 1) × Fin m → mv_poly_ring_witt_verschiebung_filtration F (t + 1) m := fun v => C (d ^ (2 * coeff_eval_irreducibility_height_bounds p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have h_kappa_in_set : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' h_kappa_in_set, pow_add, Nat.add_sub_cancel' h_kappa_in_set]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (index_map_x v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (witt_coefficient_p_adic_valuation_bounds f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * coeff_eval_irreducibility_height_bounds p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * coeff_eval_irreducibility_height_bounds p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := pos_power_term v.2
      have hw := h_span_2 v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → mv_poly_ring_witt_verschiebung_filtration R (t + 1) m := fun v =>
    ∑ b ∈ (index_map_x v).support, monomial b (pre ((index_map_x v).coeff b))
  have h_coeff_eq_4 : ∀ v b, (η v).coeff b = pre ((index_map_x v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, algebra_preimage_zero hinj]
  have eta_map_eq : ∀ v, map (algebraMap R F) (η v) = index_map_x v := fun v => by
    ext b
    rw [coeff_map, h_coeff_eq_4, algebra_preimage_maps_back (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, h_coeff_eq_4] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * coeff_eval_irreducibility_height_bounds p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, algebra_preimage_zero hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((witt_coefficient_p_adic_valuation_bounds f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [h_span_2] at h1
    push_cast at h1 ⊢
    linarith
  · rw [h_coeff_eq_4]
    have hr := (witt_coefficient_p_adic_valuation_bounds f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * coeff_eval_irreducibility_height_bounds p v) = algebraMap R F (pre ((index_map_x v).coeff b)) := by
      rw [algebra_preimage_maps_back (hexists v b)]
      change _ = (C (d ^ (2 * coeff_eval_irreducibility_height_bounds p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases degree_bounded_valuation_degree_constraint Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((index_map_x v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * coeff_eval_irreducibility_height_bounds p v : ℕ) : ℤ) := by
        have hw := h_span_2 v
        have hq := pos_power_term v.2
        have h_delta_prime_bound := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * coeff_eval_irreducibility_height_bounds p v ≤ 4 * (t + 1 + 1) * (g + 1) * coeff_eval_irreducibility_height_bounds p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [h_valuation_ring_prop]
    exact witt_coefficient_eval_formula f m hΔ η eta_map_eq A x v

end bounded_height_framework.V.four_distinct_indices
