import Proofs.witt_vector_eval

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

private theorem valuation_prod_finset {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (c i)) : valuation_weight_filtration.coeff_in_filter_scaled Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).approx_eq_gamma (by push_cast; ring)

private theorem valuation_matrix_det_polynomial_system_degree_bounds {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (M i j)) : valuation_weight_filtration.coeff_in_filter_scaled Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun σ _ => ?_
  have hp := valuation_prod_finset (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.tag_negate

private theorem neg_one_pow_divisibility (k : ℕ) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((valuation_weight_filtration.coeff_in_filter_scaled.one_2 (p := p) (Φ := Φ) (m := m)).tag_negate.pow k).approx_eq_gamma (by simp)
end Weight

section h_section_9
variable {N : ℕ}

private theorem succ_above_injective (j : Fin N) : Function.Injective (skip_index_height_and_lattice_definitions j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [skip_index_height_and_lattice_definitions] at h'
  ext
  split_ifs at h' <;> omega

private theorem succ_above_surjective_onto {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), skip_index_height_and_lattice_definitions j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [skip_index_height_and_lattice_definitions]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [skip_index_height_and_lattice_definitions]
    split_ifs <;> omega

private theorem succ_above_eq_succ_above {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    skip_index_height_and_lattice_definitions j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [skip_index_height_and_lattice_definitions, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end h_section_9

private theorem alternating_det_expansion_zero {R : Type*} [CommRing R] {n : ℕ}
    (Y : Fin n → Fin (n + 1) → R) (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) =
      0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ
      i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section sigma_type_of_fin_pairs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem ghost_component_generator_in_filtration_one (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (fun _ : ι => m + 1) K l) :=
  (graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).approx_eq_gamma
    (by simp)

omit [Fact p.Prime] in
private theorem elementary_sym_monotone : Monotone (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  valuation_weight_filtration.weight_filtration_monotone _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_zero_of_witt_vector_polynomial_bounds_2 (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
  simp [teichm_ller_lift]
  rfl

private theorem determinant_valuation_bound_polynomial_system_degree_bounds_4 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (witt_vector_alternating_det p K m y j) :=
  ((neg_one_pow_divisibility (j : ℕ)).mul (valuation_matrix_det_polynomial_system_degree_bounds _ fun _ _ => ghost_component_generator_in_filtration_one p K m _)).approx_eq_gamma (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem determinant_coeff_zero_formula {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (witt_vector_alternating_det p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (teichm_ller_lift p (fun _ : ι => m + 1) K (y b (skip_index_height_and_lattice_definitions j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, witt_vector_alternating_det, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_coefficient_power [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    map_stab p (fun _ : ι => m + 1) K (signed_determinant_polynomial K y j) = (witt_vector_alternating_det p K m y j).coeff 0 ^ p ^ m := by
  rw [determinant_coeff_zero_formula, ← iterateFrobenius_def (p := p)]
  simp only [signed_determinant_polynomial, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [map_stab, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_zero_orthogonality {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (witt_vector_alternating_det p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (alternating_det_expansion_zero (fun b i => (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [determinant_coeff_zero_formula]
  simp only [succ_above_eq_succ_above]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_zero_nonzero_injective_polynomial_system_degree_bounds {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (witt_vector_alternating_det p K m y j).coeff 0 ≠ 0 := by
  rw [determinant_coeff_zero_formula]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (skip_index_height_and_lattice_definitions j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (skip_index_height_and_lattice_definitions j i) = y b' (skip_index_height_and_lattice_definitions j i') :=
      congrArg (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, skip_index_height_and_lattice_definitions j i) : Fin (N - 1) × Fin N) = (b', skip_index_height_and_lattice_definitions j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, succ_above_injective j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (teichm_ller_lift p (fun _ : ι => m + 1) K (y b (skip_index_height_and_lattice_definitions j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, coeff_zero_of_witt_vector_polynomial_bounds_2] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem coeff_zero_cramer_solving {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (computable_with_exp_bound K fun _ : ι => m + 1),
      (∀ b, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b i) =
        if i = j then witt_vector_alternating_det p K m y j₁ else 0) ∧
      (∑ b, c b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(witt_vector_alternating_det p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := succ_above_surjective_onto hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => teichm_ller_lift p (fun _ : ι => m + 1) K (y b (skip_index_height_and_lattice_definitions j₁ i))
  have exists_orthogonal_nilpotent_element : witt_vector_alternating_det p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have height_bound_bilinear : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b i) =
        if i = j then witt_vector_alternating_det p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := succ_above_surjective_onto hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, exists_orthogonal_nilpotent_element, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (succ_above_injective j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, height_bound_bilinear, ?_⟩
  · refine ((neg_one_pow_divisibility (j₁ : ℕ)).mul ?_).approx_eq_gamma (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (valuation_matrix_det_polynomial_system_degree_bounds (γ := 1) _ fun r s => ?_).approx_eq_gamma (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact valuation_weight_filtration.coeff_in_filter_scaled.one_2.mono (elementary_sym_monotone p K m) zero_le_one
      · exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
    · exact ghost_component_generator_in_filtration_one p K m _
  · have weighted_summable_submodule : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (witt_vector_alternating_det p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (height_bound_bilinear i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (witt_vector_alternating_det p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, coeff_zero_orthogonality p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [weighted_summable_submodule i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      weighted_summable_submodule j hj, if_pos rfl] at key
    have e : (witt_vector_alternating_det p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (witt_vector_alternating_det p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (coeff_zero_nonzero_injective_polynomial_system_degree_bounds p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end sigma_type_of_fin_pairs

theorem witt_vector_divisibility_conditions_hold : witt_vector_divisibility_conditions := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨ghost_component_generator_in_filtration_one p K m, determinant_valuation_bound_polynomial_system_degree_bounds_4 p K m y, frobenius_coefficient_power p K m y,
    fun _ _ hj => coeff_zero_cramer_solving p K m y hy hj⟩

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
