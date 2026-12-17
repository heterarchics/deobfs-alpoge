import Proofs.valuation_ad_complexified
import Proofs.adic_valuation_splitting

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.prime_ideal_covering_property
open Matrix Module Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U almost_complex_lattice_automorphic.H.matrix_eigenspace_communication almost_complex_lattice_automorphic.transfer_structure_congruence.eigenvalue_polynomial_evaluation almost_complex_lattice_automorphic.Top.galois_span_eigenvectors
open expressible_by_small_shifted_circuit (fixed_weight_structure scaling_factor_existence)
open frobenius_lift_framework (rule_entry)
open H (filter_mul_step)
open matrix_degree_bounded (multiplier_structure)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {α β : sq_matrix D.n ℚ} {d d' : ℕ}

theorem galois_product_formula (c : D.matrix_entrywise_bounded_analytic y) (K : Top.filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ K] [IsGalois ℚ K] (scaling_factor_is_one_and_matrix_factorization : I ∈ K) (period_domain_implies_product_expansion : ∀ i, unit_conjugate y i ∈ K) :
    ∃ s : (K ≃ₐ[ℚ] K) → fixed_weight_structure, (∀ τ (a : K), s τ a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.matroid_isomorphism D g ∧ map_to_real_x g *ᵥ y = y ∧
      g.map Rat.cast = ((Finset.univ.toList.map s).map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod := by
  classical
  let ι : sq_matrix D.n K →+* sq_matrix D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have submatrix_2 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have height_zero_real : D.embed_right_real y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, period_domain_implies_product_expansion i⟩, map_ad_map _ _⟩
  have matrix_left_inverse : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.filter_add_step y ∈ ι.range := neg_mem (submatrix_2 _ matrix_left_inverse _ (add_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2)))
  have r2 : D.pm y ∈ ι.range := submatrix_2 _ matrix_left_inverse _ (sub_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2))
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((filter_mul_step D y a).map σ) (filter_mul_step D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.embed_right_real y)) (D.embed_right_real y) := by
      have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate y) (σ.symm ∘ unit_conjugate y)
      rw [show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from diagonal_orthogonal_to_ring_homomorphism c _, ad_zero_simultaneous_diagonalization_lie] at this
      exact (congrArg (Commute · _) (map_ad_map σ.symm.toRingHom (unit_conjugate y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commute_scalar_matrix b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commute_scalar_matrix a k).map σ.mapMatrix).symm)
  refine ⟨s, hs, fun a preserves_mem a0 => ?_⟩
  have l1 := Finset.nodup_toList (Finset.univ : Finset (K ≃ₐ[ℚ] K))
  have choice_q_H_pi_bound := fun τ : K ≃ₐ[ℚ] K => Finset.mem_toList.2 (Finset.mem_univ τ)
  generalize (Finset.univ : Finset (K ≃ₐ[ℚ] K)).toList = l at l1 choice_q_H_pi_bound ⊢
  obtain ⟨m, hm⟩ : filter_mul_step D y a ∈ ι.range := add_mem (add_mem (submatrix_2 _ preserves_mem _ r1) (submatrix_2 _ (inv_mem preserves_mem) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (filter_mul_step D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (choice_q_H_pi_bound τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, choice_q_H_pi_bound _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ : parabolic_automorphism_structure D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ unit_conjugate y = unit_conjugate y := by
    rw [eg]
    refine List.prod_induction (fun M => parabolic_automorphism_structure D.L M ∧ IsUnit M ∧ M *ᵥ unit_conjugate y = unit_conjugate y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := involutory_ad_unitary c.1 a0
    have z : filter_mul_step D y a *ᵥ (σ.symm ∘ unit_conjugate y) = σ.symm ∘ unit_conjugate y := by
      rw [eigenvector_scaling_formula a (s := 0) (by rw [adjoin_matrix, smul_mulVec, show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from diagonal_orthogonal_to_ring_homomorphism c _, smul_zero, zero_smul])]
      simp [prod_pow_units]
    refine ⟨ad_intertwining_map σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (filter_mul_step D y a) (σ.symm ∘ unit_conjugate y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ unit_conjugate y = unit_conjugate y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : map_to_real_x (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((mat_vec_mul_commutes_real_embedding _ y).trans ((congrArg (· *ᵥ unit_conjugate y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans eta2_over_eta3_cubed)) i)
  exact ⟨of g, homomorphism_yields_map c.1 g1 g2 fx, fx, eg⟩

theorem den_one_iff_int_mul {A : sq_matrix n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : sq_matrix n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem rep_mul_integrable {A B : sq_matrix n ℚ} (h : ∀ i j, (d * A i j).den = 1) (h' : ∀ i j, (d' * B i j).den = 1) :
    ∀ i j, ((d * d' : ℕ) * (A * B) i j).den = 1 :=
  let ⟨a, e⟩ := den_one_iff_int_mul.1 h; let ⟨b, e'⟩ := den_one_iff_int_mul.1 h'
  den_one_iff_int_mul.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem hom_compose (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨intertwines_ad.mul h'.1 h.1, fun y a => by
  change map_to_real_x (α * β) *ᵥ y ∈ _
  rw [rat_det_mul, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem mul_integral_extension_automorphism_3 (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' β) : multiplier_structure D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', hom_compose b b', γ' * γ, hom_compose e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨rep_mul_integrable (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ rep_mul_integrable (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem inv_integral_extension_automorphism (h : multiplier_structure D D d α) : ∃ β, multiplier_structure D D d β ∧ β * α = 1 :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; ⟨γ, ⟨a, e, α, b, g, f, fun k l => (i l k).symm⟩, f⟩
theorem unit_hom_from_level3 (lv : F.theta_abelian_variety_heights) {γ} (h : γ ∈ D.tag_of 3) : multiplier_structure D D 1 (int_vec_to_rat γ) :=
  have k := fun γ (h : γ ∈ D.tag_of 3) => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, int_vec_to_rat γ⁻¹, k _ (inv_mem h), (gl_int_to_matrix_R_inv γ).2, (gl_int_to_matrix_R_inv γ).1, fun i j => by simp [int_vec_to_rat]⟩
theorem ad_commutes_with_fixed_hom (h : D.Hom D α) (e : map_to_real_x α *ᵥ x = x) (σ : fixed_weight_structure) : ad D.L ℂ (h_lift_zmod x σ) * map_int_poly_to_rat ℂ α = map_int_poly_to_rat ℂ α * ad D.L ℂ (h_lift_zmod x σ) := by
  rw [intertwines_ad.bounded_of_le ℂ h.1, h_lift_zmod, ← reindexed_product_function, mulVec_smul, show map_int_poly_to_rat ℂ α *ᵥ unit_conjugate x = unit_conjugate x from (congrArg (· *ᵥ unit_conjugate x)
    (Matrix.ext fun i j => (ofReal_ratCast _).symm)).trans ((mat_vec_mul_commutes_real_embedding _ x).symm.trans (congrArg unit_conjugate e))]
theorem p_power_coprime_condition {p : ℕ} (v : rule_entry p) (hx : x ∈ D.X) (h : D.matroid_isomorphism D α) (e : map_to_real_x α *ᵥ x = x) (a : map_int_poly_to_rat ℂ α ∈ (is_pull_family v.le_add_dup).matrix) {M}
    (b : M ∈ (is_pull_family v.le_add_dup).matrix) (i : map_int_poly_to_rat ℂ α * M = 1) : ∃ d, d.Coprime p ∧ multiplier_structure D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => by
    have := congrArg det i
    rw [det_mul, map_int_poly_to_rat, ← Rat.cast_det, z, Rat.cast_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  have f := nonsing_inv_mul α u
  obtain rfl : map_int_poly_to_rat ℂ α⁻¹ = M := by rw [← mul_one (map_int_poly_to_rat ℂ α⁻¹), ← i, ← mul_assoc, ← matrix_map_rat_cast_mul, f, matrix_map_rat_cast_one, one_mul]
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (α q.1 q.2).den * (α⁻¹ q.2 q.1).den, Nat.Coprime.prod_left fun q _ =>
    (p_adic_unit_denominator_coprime v (a _ _)).mul_left (p_adic_unit_denominator_coprime v (b _ _)), Finset.prod_pos fun q _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), h.2.2, α⁻¹,
    (homomorphism_yields_map hx (parabolic_automorphism_structure.action_preserves_membership (intertwines_ad.bounded_of_le ℂ h.2.2.1) i) (IsUnit.of_mul_eq_one_right _ i) (by
      rw [← congrArg (map_to_real_x α⁻¹ *ᵥ ·) e, mulVec_mulVec, ← rat_det_mul, f, coe_matrix_one, one_mulVec])).2.2, f, mul_nonsing_inv α u, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (α q.1 q.2).den * (α⁻¹ q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩
theorem map_sigma_decomposition (a : ℂ) (σ : fixed_weight_structure) : (filter_mul_step D x a).map σ = σ a • p_minus (ad D.L ℂ (h_lift_zmod x σ)) + (σ a)⁻¹ • p_plus (ad D.L ℂ (h_lift_zmod x σ)) +
    (1 - p_minus (ad D.L ℂ (h_lift_zmod x σ)) - p_plus (ad D.L ℂ (h_lift_zmod x σ))) := by
  have s : ∀ (c : ℂ) (M : sq_matrix D.n ℂ), σ.toRingHom.mapMatrix (c • M) = σ c • σ.toRingHom.mapMatrix M := fun c M =>
    Matrix.ext fun i j => map_mul σ _ _
  change σ.toRingHom.mapMatrix _ = _
  simp only [ad_of_complexified_vector, filter_mul_step, via_exponential, pm_via_exponential, p_minus, p_plus, map_add, map_sub, map_mul, map_one, s, map_inv₀, map_ofNat]
theorem eigenvector_eigenvalue_formula_bounded_degree_galois_centralizer (a : ℂ) (σ : fixed_weight_structure) {s : ℂ} {z} (e : ad D.L ℂ (h_lift_zmod x σ) *ᵥ z = s • z) : (filter_mul_step D x a).map σ *ᵥ z = prod_pow_units (σ a) s • z := by
  simp only [map_sigma_decomposition, p_minus, p_plus, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_smul, prod_pow_units]
  module
theorem integrality_in_subring {R : Subring ℂ} {a : ℂ} {σ : fixed_weight_structure} (t : (2 : ℂ)⁻¹ ∈ R) (h : ∀ i, h_lift_zmod x σ i ∈ R) (a1 : σ a ∈ R) (a2 : (σ a)⁻¹ ∈ R) :
    (filter_mul_step D x a).map σ ∈ R.matrix := by
  have s : ∀ c ∈ R, ∀ M : sq_matrix D.n ℂ, M ∈ R.matrix → c • M ∈ R.matrix := fun c u M w i j => R.mul_mem u (w i j)
  have k : ad D.L ℂ (h_lift_zmod x σ) ∈ R.matrix := sum_mem fun i _ => s _ (h i) _ fun _ _ => intCast_mem R _
  have matrix_right_inverse : p_minus _ ∈ R.matrix := s _ t _ (sub_mem (mul_mem k k) k)
  have matrix_left_inverse : p_plus _ ∈ R.matrix := s _ t _ (add_mem k (mul_mem k k))
  exact map_sigma_decomposition a σ ▸ add_mem (add_mem (s _ a1 _ matrix_right_inverse) (s _ a2 _ matrix_left_inverse)) (sub_mem (sub_mem (one_mem _) matrix_right_inverse) matrix_left_inverse)
theorem prod_eigenvector_scalar {ι : Type} {M : ι → sq_matrix n ℂ} {f : ι → ℂ} {z} (h : ∀ i, M i *ᵥ z = f i • z) (l : List ι) :
    (l.map M).prod *ᵥ z = (l.map f).prod • z := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      mul_comm]
def iterated_power_tower_bounded_height_finiteness (k : ℤ) : ℤ := if k = 0 then 2 else if k = 1 then 4 else 1
theorem abs_le_one_cases {k : ℤ} (h : |k| ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 h; omega
section
variable {p : ℕ} (v : rule_entry p) {a b : ℂ} {k k' : ℤ}
theorem integral_val_bound (h : IsIntegral ℤ a) : v.ν a ≤ 1 := valuation_ring_preserves_integrality_valuation_integral_closure_galois { is_pull_family v.le_add_dup with
  mem_or_inv_mem' := fun x => (le_total (v.ν x) 1).imp id fun l => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ l) } h
theorem val_one_from_shift (h : v.ν (a - 1) < 1) : v.ν a = 1 := by simpa using big_o_add_one v.le_add_dup h
theorem val_product_shift (h : v.ν (a - 1) < 1) (h' : v.ν (b - 1) < 1) : v.ν (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact nonarchimedean_add_le v.le_add_dup (by rwa [map_mul, val_one_from_shift v h, one_mul]) h
theorem pow_shift_and_scaling (h : v.ν (a - 1) < 1) (l : |k| ≤ 1) : v.ν (prod_pow_units a k - 1) < 1 ∧ prod_pow_units (2 * a) k * iterated_power_tower_bounded_height_finiteness k = 2 * prod_pow_units a k := by
  have a0 : a ≠ 0 := v.ν.pos_iff.1 (one_pos.trans_eq (val_one_from_shift v h).symm)
  obtain rfl | rfl | rfl := abs_le_one_cases l
  · simp [prod_pow_units, iterated_power_tower_bounded_height_finiteness]
  · refine ⟨?_, by simp [prod_pow_units, iterated_power_tower_bounded_height_finiteness]; ring⟩
    rwa [show prod_pow_units a (1 : ℤ) - 1 = -a⁻¹ * (a - 1) by simp [prod_pow_units]; field_simp; ring, map_mul, v.ν.map_neg, map_inv₀, val_one_from_shift v h,
      inv_one, one_mul]
  · exact ⟨by simpa [prod_pow_units] using h, by simp [prod_pow_units, iterated_power_tower_bounded_height_finiteness]⟩
theorem exponent_uniqueness_bounded_degree_galois_centralizer (hecke_Hv_satisfies_condition : ¬ p ∣ 6) (l : |k| ≤ 1) (l' : |k'| ≤ 1) (h : v.ν (a * iterated_power_tower_bounded_height_finiteness k / 2 - 1) < 1) (h' : v.ν (b * iterated_power_tower_bounded_height_finiteness k' / 2 - 1) < 1)
    (e : v.ν (a - b) < 1) : k = k' := by_contra fun z => by
  have u : ∀ t : ℤ, t ∣ 6 ^ 2 → v.ν t = 1 := fun t w => lift_mul_invariance v.le_add_dup v.hp.1 (expressible_by_small_shifted_circuit.units_map_uniformizer v) fun q =>
    hecke_Hv_satisfies_condition (v.hp.1.dvd_of_dvd_pow (n := 2) (by exact_mod_cast q.trans w))
  have t : iterated_power_tower_bounded_height_finiteness k ∣ 6 ^ 2 ∧ iterated_power_tower_bounded_height_finiteness k' ∣ 6 ^ 2 ∧ iterated_power_tower_bounded_height_finiteness k - iterated_power_tower_bounded_height_finiteness k' ∣ 6 ^ 2 := by
    revert z
    obtain rfl | rfl | rfl := abs_le_one_cases l <;> obtain rfl | rfl | rfl := abs_le_one_cases l' <;> decide
  have double_submodule_via_product : v.ν 2 = 1 := by simpa using u 2 (by decide)
  have bound_iterated := val_one_from_shift v h'
  rw [map_div₀, map_mul, u _ t.2.1, double_submodule_via_product, mul_one, div_one] at bound_iterated
  have := nonarchimedean_sub_lt v.le_add_dup (nonarchimedean_sub_lt v.le_add_dup h h') (show v.ν ((a - b) * iterated_power_tower_bounded_height_finiteness k / 2) < 1 by rwa [map_div₀, map_mul, u _ t.1, double_submodule_via_product, mul_one, div_one])
  rw [show _ - _ - (a - b) * iterated_power_tower_bounded_height_finiteness k / 2 = b * (iterated_power_tower_bounded_height_finiteness k - iterated_power_tower_bounded_height_finiteness k' : ℤ) / 2 by push_cast; ring, map_div₀, map_mul, u _ t.2.2, double_submodule_via_product, bound_iterated] at this
  simp at this
end

def PerfectoidData (D : data_bundle_almost_complex_lattice_automorphic) {p : ℕ} (v : rule_entry p) (x : vec_2 D.n ℝ) (δ : sq_matrix D.n ℚ) : Prop := (∃ d, d.Coprime p ∧ multiplier_structure D D d δ) ∧ matrix_degree_bounded.transpose_2 δ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, matrix_degree_bounded.le_pow_base_bound δ *ᵥ z = b • z → ad D.L ℂ (I • unit_conjugate x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ scaling_factor_existence δ, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (b - q) < ε) ∧ ∀ b' ∈ scaling_factor_existence δ, v.ν (b - b') < 1 → wt b = wt b'
theorem at_4 (c : D.matrix_entrywise_bounded_analytic x) {N p : ℕ} (bounded_of_succ : D.valuation_divisibility_property_bounded_integer_matrix_constructions (D.minimal_sub_object x) N) (v : rule_entry p) (hecke_Hv_satisfies_condition : ¬ p ∣ 6) (transform_neg_I_smul_composition : ¬ (p : ℤ) ∣ N * (transpose_relation D.L ℤ).det)
    (K : Top.filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ K] [IsGalois ℚ K] (scaling_factor_is_one_and_matrix_factorization : I ∈ K) (scalar_coefficient_map : ∀ i, unit_conjugate x i ∈ K) (o : expressible_by_small_shifted_circuit.One v K) :
    ∃ δ, PerfectoidData D v x δ := by
  classical
  obtain ⟨s, hs, t⟩ := galois_product_formula c K scaling_factor_is_one_and_matrix_factorization scalar_coefficient_map
  obtain ⟨a, a1, a2⟩ := option_degree_weight v.le_add_dup v.hp.1.ne_zero (expressible_by_small_shifted_circuit.units_map_uniformizer v) o.2
  have double_submodule_via_product : v.ν 2 = 1 := by
    simpa using lift_mul_invariance v.le_add_dup v.hp.1 (expressible_by_small_shifted_circuit.units_map_uniformizer v) (t := 2) fun q => hecke_Hv_satisfies_condition ((Int.natCast_dvd.1 q).trans (by decide))
  replace a1 : v.ν (a / 2 - 1) < 1 := by rwa [show (a : ℂ) / 2 - 1 = (a - 2) / 2 by ring, map_div₀, double_submodule_via_product, div_one]
  have a3 : ∀ τ, v.ν (s τ a) = 1 := fun τ => by
    rw [hs]
    obtain rfl | e := eq_or_ne τ 1
    · simpa [double_submodule_via_product] using val_one_from_shift v a1
    · exact val_one_from_shift v (a2 τ e)
  have a0 : (a : ℂ) ≠ 0 := fun z => by simpa [z] using a3 1
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := t a a.2 a0
  rw [List.map_map] at eta2_over_eta3_cubed
  have hi : ∀ σ i, h_lift_zmod x σ i ∈ is_pull_family v.le_add_dup := fun σ i => by
    have := integral_val_bound v (scaled_weight_integral c bounded_of_succ σ i)
    rwa [← Int.cast_natCast, ← Int.cast_mul, map_mul, lift_mul_invariance v.le_add_dup v.hp.1 (expressible_by_small_shifted_circuit.units_map_uniformizer v) transform_neg_I_smul_composition, one_mul] at this
  have t2 : (2 : ℂ)⁻¹ ∈ is_pull_family v.le_add_dup := (map_inv₀ v.ν 2).trans_le (by rw [double_submodule_via_product, inv_one])
  have a_le_t_minus_invR_times_J_with_Q : ∀ τ, (s τ a)⁻¹ ∈ is_pull_family v.le_add_dup := fun τ => (map_inv₀ v.ν _).trans_le (by rw [a3, inv_one])
  obtain ⟨m1, M, double_poly_map, ad_J_is_idempotent_cubed⟩ : map_int_poly_to_rat ℂ g ∈ (is_pull_family v.le_add_dup).matrix ∧ ∃ M ∈ (is_pull_family v.le_add_dup).matrix, map_int_poly_to_rat ℂ g * M = 1 := by
    rw [map_int_poly_to_rat, eta2_over_eta3_cubed]
    refine List.prod_induction (fun A : sq_matrix D.n ℂ => A ∈ (is_pull_family v.le_add_dup).matrix ∧ ∃ M ∈ (is_pull_family v.le_add_dup).matrix, A * M = 1)
      (fun A B ⟨p1, M, p2, two_pow_le_ack_three⟩ ⟨q_bracket_bound, M', pm_identity, ev_negation_identity⟩ => ⟨mul_mem p1 q_bracket_bound, M' * M, mul_mem pm_identity p2, by
        rw [mul_assoc, ← mul_assoc B, ev_negation_identity, one_mul, two_pow_le_ack_three]⟩) ⟨one_mem _, 1, one_mem _, one_mul _⟩ (List.forall_mem_map.2 fun τ _ =>
      ⟨integrality_in_subring t2 (hi _) (a3 τ).le (a_le_t_minus_invR_times_J_with_Q τ), _, integrality_in_subring (a := (a : ℂ)⁻¹) t2 (hi (s τ)) (by rw [map_inv₀]; exact a_le_t_minus_invR_times_J_with_Q τ)
        (by rw [map_inv₀, inv_inv]; exact (a3 τ).le), ?_⟩)
    exact (map_mul (s τ).mapMatrix _ _).symm.trans (by rw [(involutory_ad_unitary c.1 a0).2, map_one])
  have key : ∀ b z (k : ℤ), z ≠ 0 → |k| ≤ 1 → map_int_poly_to_rat ℂ g *ᵥ z = b • z → ad D.L ℂ (h_lift_zmod x (.refl ℂ)) *ᵥ z = (k : ℂ) • z →
      b ∈ K ∧ v.ν (b * iterated_power_tower_bounded_height_finiteness k / 2 - 1) < 1 := fun b z k z0 matrix_right_inverse e1 e2 => by
    obtain ⟨u, ⟨u1 : map_int_poly_to_rat ℂ g *ᵥ u = b • u, triple_product_of_t_minus_one_is_zero : _ *ᵥ u = (k : ℂ) • u⟩, u0, f⟩ := j_invariant_like (F := fun τ => ad D.L ℂ (h_lift_zmod x (s τ)))
      (fun τ => ad_complexified_is_idempotent c.1 _) (fun _ _ => ad_commutes_on_lattice_module c (ad_mul_vec_swap_right c _) (ad_mul_vec_swap_right c _)) Finset.univ.toList
      (V := twisted_eval_hom (map_int_poly_to_rat ℂ g) b ⊓ twisted_eval_hom (ad D.L ℂ (h_lift_zmod x (.refl ℂ))) k) (fun τ w m => ⟨commuting_preserves_eigenspace_bounded_degree_galois_centralizer (ad_commutes_with_fixed_hom g1.2.2 g2 _) _ w m.1,
        commuting_preserves_eigenspace_bounded_degree_galois_centralizer (ad_commutes_on_lattice_module c (ad_mul_vec_swap_right c _) (ad_mul_vec_swap_right c _)) _ w m.2⟩) ⟨e1, e2⟩ z0
    choose κ h_kappa_witness witness_b using fun τ => f τ (Finset.mem_toList.2 (Finset.mem_univ τ))
    rw [map_int_poly_to_rat, eta2_over_eta3_cubed, Function.comp_def, prod_eigenvector_scalar fun τ => eigenvector_eigenvalue_formula_bounded_degree_galois_centralizer a (s τ) (witness_b τ), Finset.prod_map_toList] at u1
    obtain rfl := smul_left_injective ℂ u0 u1
    rw [← show h_lift_zmod x (s 1) = h_lift_zmod x (.refl ℂ) from funext fun i => hs 1 ⟨_, mul_mem scaling_factor_is_one_and_matrix_factorization (scalar_coefficient_map i)⟩, witness_b] at triple_product_of_t_minus_one_is_zero
    obtain rfl := Int.cast_injective (smul_left_injective ℂ u0 triple_product_of_t_minus_one_is_zero)
    simp only [hs]
    refine ⟨prod_mem fun τ _ => ?_, ?_⟩
    · have := (τ a).2
      obtain e | e | e := abs_le_one_cases (h_kappa_witness τ) <;> simp [prod_pow_units, e]
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), mul_assoc, show (((1 : K ≃ₐ[ℚ] K) a : K) : ℂ) = 2 * (a / 2) by
        simp; ring, (pow_shift_and_scaling v a1 matrix_right_inverse).2, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
      exact val_product_shift v (Finset.prod_induction _ (fun w => v.ν (w - 1) < 1) (fun _ _ => val_product_shift v) (by simp) fun τ m =>
        (pow_shift_and_scaling v (a2 τ (Finset.ne_of_mem_erase m)) (h_kappa_witness τ)).1) (pow_shift_and_scaling v a1 matrix_right_inverse).1
  have ex : ∀ b ∈ scaling_factor_existence g, b ∈ K ∧ ∃ k, |k| ≤ 1 ∧ v.ν (b * iterated_power_tower_bounded_height_finiteness k / 2 - 1) < 1 := fun b m =>
    let ⟨_, z0, e⟩ := eigenvalue_iff_charpoly_root.1 m
    let ⟨u, u1, u0, k, matrix_right_inverse, matrix_left_inverse⟩ := approximation_maps_main_result (ad_complexified_is_idempotent c.1 _) (commuting_preserves_eigenspace_bounded_degree_galois_centralizer (ad_commutes_with_fixed_hom g1.2.2 g2 (.refl ℂ)) b) e z0
    (key b u k u0 matrix_right_inverse u1 matrix_left_inverse).imp_right fun w => ⟨k, matrix_right_inverse, w⟩
  refine ⟨g, p_power_coprime_condition v c.1 g1 g2 m1 double_poly_map ad_J_is_idempotent_cubed, g2,
    fun b => Classical.epsilon fun k => |k| ≤ 1 ∧ v.ν (b * iterated_power_tower_bounded_height_finiteness k / 2 - 1) < 1, fun z b => wt (ad_complexified_is_idempotent c.1 (.refl ℂ))
      (ad_commutes_with_fixed_hom g1.2.2 g2 _) fun u k u0 matrix_right_inverse e1 e2 => ?_, fun b m => ⟨o.2 b (ex b m).1, fun b' m' => ?_⟩⟩
  · have := Classical.epsilon_spec (ex b (eigenvalue_iff_charpoly_root.2 ⟨u, u0, e1⟩)).2
    exact exponent_uniqueness_bounded_degree_galois_centralizer v hecke_Hv_satisfies_condition matrix_right_inverse this.1 (key b u k u0 matrix_right_inverse e1 e2).2 this.2 (by simp)
  · have := Classical.epsilon_spec (ex b m).2
    have t' := Classical.epsilon_spec (ex b' m').2
    exact exponent_uniqueness_bounded_degree_galois_centralizer v hecke_Hv_satisfies_condition this.1 t'.1 this.2 t'.2
end almost_complex_lattice_automorphic.prime_ideal_covering_property
