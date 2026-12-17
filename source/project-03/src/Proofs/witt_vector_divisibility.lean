module
public import Proofs.witt_vector_determinant

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

private theorem product_of_divisibility {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (c i)) : valuation_weight_filtration.coeff_in_filter_scaled Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).approx_eq_gamma
      (by push_cast; ring)

private theorem det_divisibility {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ} (M : Matrix n n (WittVector p S))
    (h : ∀ i j, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (M i j)) : valuation_weight_filtration.coeff_in_filter_scaled Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun σ _ => ?_
  have hp := product_of_divisibility (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.int_neg_primrec

private theorem neg_one_pow_divisibility (k : ℕ) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((valuation_weight_filtration.coeff_in_filter_scaled.one_2 (p := p) (Φ := Φ) (m := m)).int_neg_primrec.pow k).approx_eq_gamma (by simp)
end Weight

section h_section_14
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

private theorem succ_above_eq {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) : skip_index_height_and_lattice_definitions j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [skip_index_height_and_lattice_definitions, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end h_section_14

private theorem laplace_expansion_vanishing {R : Type*} [CommRing R] {n : ℕ} (Y : Fin n → Fin (n + 1) → R)
    (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) = 0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section sigma_type_of_fin_pairs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem verschieben_satisfies_ideal (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (fun _ : ι => m + 1) K l) :=
  (graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).approx_eq_gamma (by simp)

private theorem elementary_sym_monotone : Monotone (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  valuation_weight_filtration.weight_filtration_monotone _

private theorem witt_poly_coeff_zero (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
  simp [teichm_ller_lift]
  rfl

private theorem witt_vector_coefficient_identity_height_and_lattice_definitions {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (witt_determinant_height_and_lattice_definitions p K m y j) :=
  ((neg_one_pow_divisibility (j : ℕ)).mul (det_divisibility _ fun _ _ => verschieben_satisfies_ideal p K m _)).approx_eq_gamma (by simp)

private theorem coeff_zero_determinant_formula {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (witt_determinant_height_and_lattice_definitions p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i => (teichm_ller_lift p (fun _ : ι => m + 1) K (y b (skip_index_height_and_lattice_definitions j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, witt_determinant_height_and_lattice_definitions, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

private theorem frobenius_coefficient_power [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j) = (witt_determinant_height_and_lattice_definitions p K m y j).coeff 0 ^ p ^ m := by
  rw [coeff_zero_determinant_formula, ← iterateFrobenius_def (p := p)]
  simp only [determinant_polynomial_height_and_lattice_definitions, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [map_stab, iterateFrobenius_def]

private theorem orthogonality_coefficient_sum {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N) (b : Fin (N - 1)) :
    ∑ i, (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (witt_determinant_height_and_lattice_definitions p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (laplace_expansion_vanishing (fun b i => (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [coeff_zero_determinant_formula]
  simp only [succ_above_eq]

private theorem coeff_zero_nonzero_injective_height_and_lattice_definitions {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (witt_determinant_height_and_lattice_definitions p K m y j).coeff 0 ≠ 0 := by
  rw [coeff_zero_determinant_formula]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → tree_node_tree_pullback_submodule fun _ : ι => m + 1 := fun x => ⟨(y x.1 (skip_index_height_and_lattice_definitions j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (skip_index_height_and_lattice_definitions j i) = y b' (skip_index_height_and_lattice_definitions j i') := congrArg (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, skip_index_height_and_lattice_definitions j i) : Fin (N - 1) × Fin N) = (b', skip_index_height_and_lattice_definitions j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, succ_above_injective j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i => (teichm_ller_lift p (fun _ : ι => m + 1) K (y b (skip_index_height_and_lattice_definitions j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, rename_X,
      witt_poly_coeff_zero] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem existence_dual_coefficient_vector {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N} (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (computable_with_exp_bound K fun _ : ι => m + 1),
      (∀ b, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b i) = if i = j then witt_determinant_height_and_lattice_definitions p K m y j₁ else 0) ∧
      (∑ b, c b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(witt_determinant_height_and_lattice_definitions p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := succ_above_surjective_onto hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => teichm_ller_lift p (fun _ : ι => m + 1) K (y b (skip_index_height_and_lattice_definitions j₁ i))
  have exists_orthogonal_nilpotent_element : witt_determinant_height_and_lattice_definitions p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have height_bound_bilinear : ∀ i, i ≠ j₁ → ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b i) =
      if i = j then witt_determinant_height_and_lattice_definitions p K m y j₁ else 0 := by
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
    refine (det_divisibility (γ := 1) _ fun r s => ?_).approx_eq_gamma (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact valuation_weight_filtration.coeff_in_filter_scaled.one_2.mono (elementary_sym_monotone p K m) zero_le_one
      · exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
    · exact verschieben_satisfies_ideal p K m _
  · have weighted_summable_submodule : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0 = if i = j then (witt_determinant_height_and_lattice_definitions p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (height_bound_bilinear i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
      exact h
    have hz : (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 * (teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (witt_determinant_height_and_lattice_definitions p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, orthogonality_coefficient_sum p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [weighted_summable_submodule i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz, weighted_summable_submodule j hj,
      if_pos rfl] at key
    have e : (witt_determinant_height_and_lattice_definitions p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (witt_determinant_height_and_lattice_definitions p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (coeff_zero_nonzero_injective_height_and_lattice_definitions p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end sigma_type_of_fin_pairs

theorem interpolation_conditions_instance : interpolation_conditions_proposition := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨verschieben_satisfies_ideal p K m, witt_vector_coefficient_identity_height_and_lattice_definitions p K m y, frobenius_coefficient_power p K m y,
    fun _ _ hj => existence_dual_coefficient_vector p K m y hy hj⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
