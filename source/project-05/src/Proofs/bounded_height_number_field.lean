import Proofs.symplectic_matrix_factorization
import Proofs.periodic_analytic_lattice
import Proofs.bounded_star_submodule
import Proofs.diophantine_lattice_transfer
import Proofs.charpoly_integer_factorization
import Proofs.intertwining_subgroup
import Proofs.matrix_mod_n_representation
import Proofs.matrix_factorization_height

namespace matrix_quadratic_forms.factorial_growth_bounds_and_computability

open Matrix lattice_embedding_norm_bounds

open bounded_star_subalgebra Module in
theorem block_diagonal_matrix_bound : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
    Fintype.card κ ≤ N → valid_polarization_structure j E → congruence_diagonalization_property (blockDiagonal fun _ : Fin 4 => j) N →
    additive_closure_bound_property j E (dimension_bound_formula_bounded_star_subalgebra N) := by
  intro κ _ _ j E N hN h hF T hT
  obtain ⟨_, hs⟩ := h.star_ring_instance_from_alternating_form
  let i : integer_centralizer_subring j →ₗ[ℤ] Matrix κ κ ℤ := (integer_centralizer_subring j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (integer_centralizer_subring j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (integer_centralizer_subring j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.star_ring_from_alternating_form h hs).subgroup_index_finite_torsion (h.of_trace_composed_with_subtype hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (integer_centralizer_subring j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.det_is_unit, trace_mul_comm]

theorem matrix_idempotent_bound : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
    Fintype.card κ ≤ t → valid_polarization_structure j E → additive_closure_bound_property j E t → ∀ e ∈ integer_centralizer_subring j, e * e = e →
      skew_symmetric_integrality_property j e (aux_t_expression (t * t)).factorial := by
  intro κ _ _ j E t hκ hE hS e he partial_diag_product
  obtain ⟨F, adjoint, norm⟩ := hE.positive_definite_adjoint_embedding
  have modular_form_existence_from_growth : F.modular_form_existence_property (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (integer_centralizer_subring j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := modular_form_existence_from_growth.idempotent_factorial_bound
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext partial_diag_product)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (aux_t_expression (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

section
open Polynomial Finset

theorem posdef_matrix_integer_polynomial_decomposition : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : Matrix κ κ ℤ) (P : Matrix κ κ ℝ) (t : ℕ), Fintype.card κ ≤ t → P.PosDef →
    (P * h.map ((↑) : ℤ → ℝ)).PosDef → h.trace ≤ t → ∃ (r : ℕ) (q : Fin r → ℤ[X]),
      r ≤ (aux_func_power_chain t).factorial ∧
      ∑ i, aeval h (q i) * h * aeval h (q i) = (aux_func_power_chain t).factorial ^ 2 • 1 := by
  intro κ _ _ h P t hκ hP hh ht
  unfold aux_func_power_chain
  obtain ⟨l, hl, hχ, tr⟩ := posdef_integer_matrix_positive_eigenvalues hP hh
  obtain ⟨n, c, E, O, hE, hO, dvd, sc, v⟩ := charpoly_even_odd_decomposition hl hχ
  have lt (i) : l i ≤ t :=
    (single_le_sum (fun j _ => (hl j).le) (mem_univ i)).trans (tr.ge.trans (by exact_mod_cast ht))
  have build_step_result (x : ℝ) (p : 0 < x) (q : x ≤ t + 1) : ∏ i, (x + l i) ≤ ((2 * t + 1) ^ t : ℕ) := by
    refine (prod_le_prod₀ (fun i _ => (add_pos p (hl i)).le) fun i _ =>
      add_le_add q (lt i)).trans ?_
    rw [prod_const, card_univ]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hκ)
  obtain ⟨D, u, D₀, hD, a, ha⟩ :=
    bounded_integer_polynomial_divisibility (E := E) (B := (2 * t + 1) ^ t) hχ fun i => by
    obtain ⟨b, hb⟩ := dvd
    have z : aeval (l i) h.charpoly = 0 := by
      rw [← eval_map_algebraMap, hχ, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have e := congrArg (aeval (l i)) hb
    have f := v (l i)
    rw [map_mul, z, zero_mul, map_sub] at e
    rw [map_add] at f
    have := prod_pos fun j (_ : j ∈ univ) => add_pos (hl i) (hl j)
    constructor <;> linarith [build_step_result _ (hl i) ((lt i).trans (by linarith))]
  have B₀ : 0 < (2 * t + 1) ^ t := by positivity
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial D₀ (hD.trans (Nat.pow_le_pow_right B₀ (hκ.trans (Nat.le_add_right t 2))))
  let w (x : range n × range n) : ℕ :=
    (if Even x.1.1 then c x.1 else 0) * if Even x.2.1 then 0 else c x.2
  let q (j : Σ x, Fin (w x)) : ℤ[X] := (m : ℤ[X]) * u * X ^ ((j.1.1.1 + j.1.2.1) / 2)
  have e : ∑ j, q j * X * q j = ((m : ℤ[X]) * u) ^ 2 * (E * O) := by
    rw [Fintype.sum_sigma, hE, hO, ← sum_coe_sort (range n), ← sum_coe_sort (range n), sum_mul_sum,
      ← Fintype.sum_prod_type', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [q, sum_const, card_univ, Fintype.card_fin, w]
    split_ifs with e₁ e₂ e₂
    · simp
    · obtain ⟨i, hi⟩ := e₁.add_odd (Nat.not_even_iff_odd.1 e₂)
      rw [smul_mul_smul_comm, ← pow_add, hi, show (2 * i + 1) / 2 = i by omega, mul_smul_comm]
      congr 1
      ring
    all_goals simp
  refine ⟨_, q ∘ (Fintype.equivFin _).symm, le_trans ?_ (Nat.self_le_factorial _), ?_⟩
  · have s : ∑ k ∈ range n, c k ≤ (2 * t + 1) ^ t :=
      Nat.cast_le (α := ℝ).1 (sc.trans_le (build_step_result 1 one_pos (by linarith [t.cast_nonneg (α := ℝ)])))
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun x : range n × range n => c x.1 * c x.2) fun x _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [Fintype.sum_prod_type' (f := fun x y : range n => c x * c y), ← sum_mul_sum, sum_coe_sort,
        ← sq]
      exact (Nat.pow_le_pow_left s 2).trans (Nat.pow_le_pow_right B₀ (Nat.le_add_left 2 t))
  · obtain ⟨b, hb⟩ := dvd
    have f : ∑ j, q j * X * q j = ((D * m : ℕ) : ℤ[X]) ^ 2 +
        h.charpoly * ((m : ℤ[X]) ^ 2 * (a * (E * u + D) - u ^ 2 * E * b)) := by
      rw [e]
      push_cast
      linear_combination (m : ℤ[X]) ^ 2 * (E * u + D) * ha - (m : ℤ[X]) ^ 2 * u ^ 2 * E * hb
    have := congrArg (aeval h) f
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_sum, map_pow,
      map_natCast] at this
    simp only [map_mul (aeval h) _ (q _), map_mul (aeval h) (q _), aeval_X] at this
    rw [hm, nsmul_eq_mul, mul_one, Nat.cast_pow, ← this]
    exact Equiv.sum_comp (Fintype.equivFin _).symm fun j => aeval h (q j) * h * aeval h (q j)

end

section
open Polynomial

theorem additive_subgroup_matrix_factorial_bound_factorial_growth_bounds_and_computability_3 : ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
    (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → lattice_bijection_property Λ W → complex_structure_property (extend_matrix_with_unit_column W) j →
    additive_closure_bound_property j (-J (Fin h) ℤ) t → lattice_omega_condition Λ Ω t.factorial →
      matrix_factorization_property_matrix_quadratic_forms Ω W (aux_func_power_plus_square t).factorial := by
  have norm_and_distance_bounds_for_embeddings := posdef_matrix_integer_polynomial_decomposition
  unfold aux_func_power_plus_square
  generalize aux_func_power_chain = H at norm_and_distance_bounds_for_embeddings ⊢
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, n_count, hQ, hM⟩ p' span ⟨sym_implies, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := exists_polarization_decomposition sym_implies
  obtain ⟨j'', p'', h_annihilator⟩ := exists_polarization_decomposition hW
  obtain rfl : j' = j'' := p'.relation_descend (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [n_count] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, lambda_slope⟩ :=
    complex_structure_property.equiv_between_generators p' p (T := N⁻¹ * Q) fun m => lattice_membership_via_integer_combination.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (lattice_membership_via_integer_combination.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, h_lin_indep_4⟩ :=
    complex_structure_property.equiv_between_generators p p' (T := M * (t.factorial • N)) fun m => lattice_membership_via_integer_combination.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (lattice_membership_via_integer_combination.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.partial_encoding_roundtrip h_annihilator (valid_polarization_structure.diophantine_bound_lattice_transfer h_annihilator card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') lambda_slope h_lin_indep_4
      (complex_structure_property.integer_matrix_injectivity p (by
      have c : (t.factorial • (1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ)).map ((↑) : ℤ →
        ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [integer_matrix_map_commutes_with_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc,
        Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, n_count, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u,
          Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := norm_and_distance_bounds_for_embeddings _ _ _ (aux_t_squared_expression t) (card.trans le_add_self) pr.positive
    (pr.sum_is_posdef h_annihilator ha free) (by
      rw [trace_sum, aux_t_squared_expression]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ integer_centralizer_subring j := intertwining_equiv_characterization.1
    (sum_mem fun i _ => intertwining_composition (pr.adjoint_membership_transfer h_annihilator (ha i)) (ha i))
  have pull := pr.polynomial_eval_quadratic_identity h_annihilator.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (aux_t_squared_expression t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x =>
    p.exists_intertwining_matrix_matrix_quadratic_forms p' (a := Φ x) (nsmul_mem (intertwining_composition (ha _)
    (intertwining_equiv_characterization.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull,
    ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end

section

theorem group_action_matrix_integer_sum_existence : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (integer_centralizer_subring j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
      Fintype.card κ ≤ t →
    Fintype.card G ≤ t → trace_pairing_representative j t.factorial → (∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) t.factorial) →
    (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
    (∀ γ s u (a b : integer_centralizer_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
    ∃ (r : ℕ) (y : Fin r → integer_centralizer_subring j),
      polarization_condition_matrix_quadratic_forms_2 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k))
        (aux_func_factorial_product t).factorial := by
  intro κ G _ _ _ _ j α E t hκ hG dual hE tr move
  unfold aux_func_factorial_product
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := equivariant_additive_hom_exists (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := zmodq_module_extension hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have modular_form_existence_from_growth : F.modular_form_existence_property (aux_t_factorial_cubed t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := torsion_via_dual_pairing dim ring_module_structure.integral_embedding_implies (by
      positivity) (exists_map_global inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    modular_form_existence_from_growth.scaled_idempotent_factorial_bound (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := matrix_identity_from_sums hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, full_matrix_from_sum_factorial hE (by positivity) key⟩

end

theorem equivariant_integer_matrix_existence : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type) (E : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → trace_pairing_representative j t.factorial → polarization_condition_matrix_quadratic_forms_2 j E t.factorial →
      polarization_condition_matrix_quadratic_forms_3 j ρ χ E →
    (∀ s a, intertwining_matrix j j a → ∃ a', intertwining_matrix j j a' ∧ conjugation_compatibility_theta_galois_modular (ρ s) (ρ s) a a') →
    ∃ E', polarization_condition_matrix_quadratic_forms_2 j E' (aux_func_shifted_arg t).factorial ∧ ∀ s,
      modular_polarization_relation (ρ s) (χ s) E' E' := by
  have h := group_action_matrix_integer_sum_existence
  unfold aux_func_shifted_arg
  generalize aux_func_factorial_product = H at h ⊢
  intro κ G _ _ _ j ρ χ E t hκ dual binomial_poly_def ⟨conj, keep⟩ lin
  obtain ⟨α, hα⟩ := ring_aut_from_conjugation lin
  choose F alt pos conj using conj
  have hF s := equivariance_modular_characterization.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (modular_ring_type.int_div_coe_div (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : modular_ring_type) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : integer_centralizer_subring j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := modular_ring_type.exp_map_injective (by
    rw [int_matrix_map_mul_matrix_quadratic_forms_3, int_matrix_map_mul_matrix_quadratic_forms_3, transpose_map, hα, hα, hF, hF, equivariance_action_composition,
      equivariance_action_composition, ← hF, ← hF,
      ← group_action_matrix_product, ← equivariance_action_transpose_product, ← transpose_map, ← int_matrix_map_mul_matrix_quadratic_forms_3,
        ← int_matrix_map_mul_matrix_quadratic_forms_3, e])
  let π : modular_ring_type →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := modular_ring_type.exp_map_injective (by
    rw [hF, hF, equivariance_action_composition, ← equivariance_modular_characterization.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (binomial_poly_def.preserved_under_relation (alt 1) (pos 1) (conj 1)).ring_aut_triviality t.factorial_ne_zero (trace u)
      (fun a b e => by
        simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by
        decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.congruence_divisibility_trans d)
    (by rintro ⟨s⟩; exact (binomial_poly_def.preserved_under_relation (alt s) (pos s) (conj s)).congruence_divisibility_trans d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => equivariance_modular_characterization.2 ?_⟩
  change (Int.castRingHom modular_ring_type).mapMatrix _ = group_action_on_matrices ρ χ γ
    ((Int.castRingHom modular_ring_type).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → modular_ring_type) =
      group_action_on_matrices ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [int_matrix_map_mul_matrix_quadratic_forms_3, int_matrix_map_mul_matrix_quadratic_forms_3, transpose_map, hα, hF, group_action_matrix_product,
      equivariance_action_transpose_product]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (equivariance_action_composition ρ χ γ s _).symm).trans (term (γ * s)).symm

end matrix_quadratic_forms.factorial_growth_bounds_and_computability

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.factorial_growth_bounds_and_computability

open NumberField lattice_embedding_norm_bounds bounded_star_subalgebra Height

def aux_func_bnS_top_level (b n S : ℕ) : ℕ := height_bound_formula_matrix_quadratic_forms_3 b n (aux_func_bS_composition b S).factorial
  (aux_bnst_bound b n S (bound_b_k b (aux_func_bS_composition b S).factorial))

structure bounded_height_number_field_structure (b n S : ℕ) : Prop where
  l_function_interpolation_from_existence : bounded_implication_scheme b n fun F => ∀ χ, is_Hecke_character χ →
    ∃ P, polarization_condition_matrix_quadratic_forms_2 F.complex P (aux_func_bS_composition b S).factorial ∧ ∀ s,
      modular_polarization_relation (F.law s) (χ s) P P
  equations : ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K),
    Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    bounded_degree_property_matrix_quadratic_forms b n A → bounded_chart_characterization (aux_func_bnS_top_level b n S) (logHeight₁ · ≤ aux_func_bnS_top_level b n S) A
  transfer_structure_instance_solution_search_encoding : ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K), 2 ≤ n →
    Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → bounded_degree_property_matrix_quadratic_forms b n A →
      ∃ m, ∃ c : construction_data_structure_matrix_quadratic_forms (topological_krull_dim A) (aux_func_bS_composition b S).factorial m,
        c.good_hypotheses K n ∧ c.choice_admissibility (aux_func_bnS_expansion b n S) ∧ c.character_origin_condition A
  classes : ∀ g ≤ b, exists_conjugate_pair g (min b n) n (aux_func_final_composite b n S)

def uniform_bounded_height_conjecture_factorial_growth_bounds_and_computability : Prop :=
  ∀ e C, elimination_height_bounds.growth_valuation_discriminant_bounds e C → ∀ b n E, composed_bound_function_matrix_quadratic_forms e C b ≤ E →
    bounded_height_number_field_structure b n (aux_bne_expression b n E)

end matrix_quadratic_forms.factorial_growth_bounds_and_computability

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms.factorial_growth_bounds_and_computability

open lattice_embedding_norm_bounds bounded_star_subalgebra

attribute [local irreducible] Computable

attribute [local fun_prop] discriminant_bound_number_field.discriminant_log_bound_coefficient_computability auxiliary_function_computability
    computable_auxiliary_function
  computable_factorial_bound_lattice_embedding_norm_bounds complexity_bound_computable_matrix_quadratic_forms bounding_constant_computable aux_t_expression_a_is_computable

@[fun_prop] theorem aux_h_list_length_sum_computable : Computable aux_h_list_length_sum :=
  computable_function_closure.computable_sum_of_computable_nat_list (computable_function_closure.computable_map_of_computable computable_bounded_integer_set
    (computable_function_closure.computable_length_of_computable .snd))

@[fun_prop] theorem dimension_bound_formula_computable : Computable dimension_bound_formula_bounded_star_subalgebra := by
  unfold dimension_bound_formula_bounded_star_subalgebra
  fun_prop

@[fun_prop] theorem bounding_function_n_computable : Computable factorial_power_bound_matrix_quadratic_forms_2 := by
  unfold factorial_power_bound_matrix_quadratic_forms_2
  fun_prop

@[fun_prop] theorem degree_bound_explicit_computable : Computable discriminant_bound_number_field.power_tower_base := by
  unfold discriminant_bound_number_field.power_tower_base
  fun_prop

@[fun_prop] theorem computable_aux_func_t_squared : Computable composite_factorial_power_auxiliary := by
  unfold composite_factorial_power_auxiliary
  fun_prop

@[fun_prop] theorem bounding_function_computability : Computable aux_t_factorial_cubed := by
  unfold aux_t_factorial_cubed
  fun_prop

@[fun_prop] theorem computable_aux_func_factorial_product : Computable aux_func_factorial_product := by
  unfold aux_func_factorial_product
  fun_prop

@[fun_prop] theorem computable_aux_func_power_chain : Computable aux_func_power_chain := by
  unfold aux_func_power_chain
  fun_prop

@[fun_prop] theorem computable_eval_with_offset : Computable eval_with_offset := by
  unfold eval_with_offset
  fun_prop

@[fun_prop] theorem aux_power_of_three_computable : Computable aux_power_of_three := by
  unfold aux_power_of_three
  fun_prop

@[fun_prop] theorem computable_double_factorial_times_n : Computable double_factorial_times_n := by
  unfold double_factorial_times_n
  fun_prop

@[fun_prop] theorem tower_height_bound_computability : Computable tower_height_bound_matrix_quadratic_forms := by
  unfold tower_height_bound_matrix_quadratic_forms
  fun_prop

@[fun_prop] theorem aux_func_n_power_self_computability : Computable aux_func_n_power_self := by
  unfold aux_func_n_power_self
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_2 : Computable fun a => aux_bn_exponential_bound (b a) (S a) := by
  unfold aux_bn_exponential_bound
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_3 : Computable fun a => tower_exponent_bound_matrix_quadratic_forms (b a) (S a) := by
  unfold tower_exponent_bound_matrix_quadratic_forms
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_4 : Computable fun a => filtration_product_bound_instance (b a) (S a) := by
  unfold filtration_product_bound_instance
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_factorial_growth_bounds_and_computability_5 : Computable fun a => bound_b_k (b a) (S a) := by
  unfold bound_b_k
  fun_prop

@[fun_prop] theorem computable_parametric_factorial_growth_bounds_and_computability_2 :
    Computable fun a => aux_func_bS_composition (b a) (S a) := by
  unfold aux_func_bS_composition aux_func_shifted_arg
  fun_prop

@[fun_prop] theorem computable_parametric_factorial_growth_bounds_and_computability_3 (hk : Computable k) :
    Computable fun a => aux_bsk_exponent (b a) (S a) (k a) := by
  unfold aux_bsk_exponent aux_func_power_plus_square
  fun_prop

@[fun_prop] theorem computable_parametric_factorial_growth_bounds_and_computability_4 (hk : Computable k) :
    Computable fun a => aux_ghm_exponent (b a) (S a) (k a) := by
  simp only [aux_ghm_exponent, ← aux_h_list_length_sum.eq_1]
  fun_prop

@[fun_prop] theorem computable_lambda_b_S_k_factorial_growth_bounds_and_computability_4 (hk : Computable k) :
    Computable fun a => aux_bsk_sum (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [aux_bsk_sum, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_lambda_b_n_S : Computable fun a => aux_bne_expression (b a) (n a) (S a) := by
  simp only [aux_bne_expression]
  fun_prop

@[fun_prop] theorem computable_lambda_b_n_k_S (hk : Computable k) :
    Computable fun a => height_bound_formula_matrix_quadratic_forms_3 (b a) (n a) (k a) (S a) := by
  unfold height_bound_formula_matrix_quadratic_forms_3
  fun_prop

@[fun_prop] theorem computable_parametric_factorial_growth_bounds_and_computability_5 (hk : Computable k) :
    Computable fun a => aux_bnst_bound (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + eval_with_offset B := by
    fun_prop
  have v : Computable fun x : ℕ × ℕ =>
    x.2 + 3 ^ (discriminant_bound_number_field.iterated_disc_bound_coeff x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by
    fun_prop
  have w : Computable fun a => aux_bsk_exponent (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [aux_bnst_bound] using u.comp (computable_function_closure.computable_add_height_and_lattice_definitions
    (computable_function_closure.computable_add_height_and_lattice_definitions (v.comp (hn.pair d))
    (v.comp (hn.pair (degree_bound_explicit_computable.comp (computable_function_closure.computable_add_height_and_lattice_definitions hb hk))))) w)

theorem computable_unfiltered_coeff : Computable fun a => aux_func_bnS_top_level (b a) (n a) (S a) := by
  unfold aux_func_bnS_top_level
  fun_prop

theorem computable_parametric_factorial_growth_bounds_and_computability_6 : Computable fun a => aux_func_bnS_expansion (b a) (n a) (S a) := by
  have k := computable_function_closure.nat_factorial_computable (computable_parametric_factorial_growth_bounds_and_computability_2 hb hS)
  have l := computable_lambda_b_S_factorial_growth_bounds_and_computability_5 hb k
  have B := computable_parametric_factorial_growth_bounds_and_computability_5 hb hS hn l
  have D := computable_function_closure.computable_add_height_and_lattice_definitions (computable_function_closure.computable_add_height_and_lattice_definitions
    (computable_lambda_b_n_k_S hb B hn k)
    (computable_function_closure.computable_mul_height_and_lattice_definitions (computable_function_closure.computable_mul_height_and_lattice_definitions hn B)
      (computable_function_closure.computable_mul_height_and_lattice_definitions (.const 2) (computable_function_closure.computable_pow_height_and_lattice_definitions l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [aux_func_bnS_expansion] using
    computable_function_closure.computable_add_height_and_lattice_definitions (u.comp (computable_function_closure.computable_pow_height_and_lattice_definitions (.const 3)
      (computable_function_closure.computable_mul_height_and_lattice_definitions D D))) (computable_function_closure.computable_add_height_and_lattice_definitions
      (computable_function_closure.computable_add_height_and_lattice_definitions k D) D)

theorem computable_factorial_growth_bounds_and_computability : Computable fun a => aux_func_final_composite (b a) (n a) (S a) := by
  unfold aux_func_final_composite
  fun_prop

end matrix_quadratic_forms.factorial_growth_bounds_and_computability

end
