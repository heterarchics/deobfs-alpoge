import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open Matrix

variable {K : Type} [Field K]

theorem determinant_absolute_value_bound_height_and_lattice_definitions_3 (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, abv (A i j) ≤ c) :
    abv A.det ≤ k n.factorial * c ^ n := by
  rw [Matrix.det_apply]
  have h := hk (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => Equiv.Perm.sign σ • ∏ i, A (σ i) i) (c ^ n) (pow_nonneg hc n) (fun σ _ => by
      rw [abv.map_units_int_smul, abv.map_prod]
      calc ∏ i, abv (A (σ i) i) ≤ ∏ _i : Fin n, c :=
            Finset.prod_le_prod₀ (fun i _ => abv.nonneg _) (fun i _ => hA _ _)
        _ = c ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

theorem determinant_cramer_bound (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (transition_matrix_existence : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hA : ∀ i j, abv (A i j) ≤ c) (x : Fin n → K)
    {Y : ℝ} (log_height_nonneg_2 : 0 ≤ Y) (hY : ∀ i, abv ((A *ᵥ x) i) ≤ Y) (i : Fin n) :
    abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n) * Y := by
  classical
  have hM : (0 : ℝ) ≤ max 1 c := le_max_of_le_left zero_le_one
  have hadj : ∀ a b, abv (A.adjugate a b) ≤ k n.factorial * max 1 c ^ n := by
    intro a b
    rw [Matrix.adjugate_apply]
    refine determinant_absolute_value_bound_height_and_lattice_definitions_3 abv k hk _ hM fun r s => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · rw [Pi.single_apply]
      split_ifs
      · rw [abv.map_one]; exact le_max_left _ _
      · rw [abv.map_zero]; exact hM
    · exact (hA r s).trans (le_max_right _ _)
  have discrete_gaussian_lattice : A.adjugate *ᵥ (A *ᵥ x) = A.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heq : A.det * x i = ∑ j, A.adjugate i j * (A *ᵥ x) j := by
    have h := congrFun discrete_gaussian_lattice i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    rfl
  have hB : 0 ≤ k n.factorial * max 1 c ^ n * Y :=
    mul_nonneg (mul_nonneg (transition_matrix_existence _) (pow_nonneg hM _)) log_height_nonneg_2
  have h := hk (Finset.univ : Finset (Fin n)) (fun j => A.adjugate i j * (A *ᵥ x) j) _ hB
    (fun j _ => by
      rw [abv.map_mul]
      exact mul_le_mul (hadj i j) (hY j) (abv.nonneg _) (mul_nonneg (transition_matrix_existence _) (pow_nonneg hM _)))
  rw [Finset.card_univ, Fintype.card_fin, ← heq, abv.map_mul] at h
  calc abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n * Y) := h
    _ = k n * (k n.factorial * max 1 c ^ n) * Y := by ring

theorem injective_selection_maximal_values {q n : ℕ} (hnq : n ≤ q) (g : Fin q → ℝ) :
    ∃ fr : Fin n → Fin q, Function.Injective fr ∧ ∀ j, j ∉ Set.range fr → ∀ i, g (fr i) ≤ g j := by
  refine ⟨fun i => Tuple.sort g (Fin.castLE hnq i), fun a b h => ?_, fun j hj i => ?_⟩
  · exact Fin.castLE_injective hnq ((Tuple.sort g).injective h)
  · have hm : n ≤ ((Tuple.sort g).symm j : ℕ) := by
      by_contra hlt
      push_neg at hlt
      refine hj ⟨⟨_, hlt⟩, ?_⟩
      show Tuple.sort g (Fin.castLE hnq ⟨_, hlt⟩) = j
      rw [show Fin.castLE hnq ⟨_, hlt⟩ = (Tuple.sort g).symm j from Fin.ext rfl]
      exact Equiv.apply_symm_apply _ _
    have hle : Fin.castLE hnq i ≤ (Tuple.sort g).symm j := by
      rw [Fin.le_iff_val_le_val]
      exact le_trans (le_of_lt i.2) hm
    have h := Tuple.monotone_sort g hle
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

theorem abs_value_log_sum_inequality (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (transition_matrix_existence : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K) (x : Fin n → K) (hx : x ≠ 0)
    (l_x_prime_eq : ∀ j, L j ⬝ᵥ x ≠ 0) (fr : Fin n → Fin q) (hfr : Function.Injective fr)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ j, j ∉ Set.range fr → ∀ i, abv (L (fr i) ⬝ᵥ x) ≤ abv (L j ⬝ᵥ x))
    (hD : 0 < abv (Matrix.of fun i j => L (fr i) j).det) (hκ : 0 < k n * k n.factorial) :
    ∑ j, Real.log ((⨆ i, abv (x i)) * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ∑ i, Real.log ((⨆ i', abv (x i')) / abv (L (fr i) ⬝ᵥ x)) +
        ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, ⨆ i, abv (L j i))) +
        ((q - n : ℕ) : ℝ) * (Real.log (k n * k n.factorial) -
          Real.log (abv (Matrix.of fun i j => L (fr i) j).det)) := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (fr i) j with ha_def_2
  set bounded_integer_matrix_independent_structure : ℝ := ⨆ i, abv (x i) with w_sup_norm
  set M : ℝ := max 1 (⨆ j, ⨆ i, abv (L j i)) with matrix_def_proof
  set κ : ℝ := k n * k n.factorial with kappa_def
  set D : ℝ := abv A.det with hd_def
  have h_descent_approx : 0 < bounded_integer_matrix_independent_structure := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [w_sup_norm]
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (x i))) i)
  have l_pos : ∀ j, L j ≠ 0 := fun j h => l_x_prime_eq j (by rw [h, zero_dotProduct])
  have h_intro_9 : ∀ j, 0 < ⨆ i, abv (L j i) := by
    intro j
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (l_pos j)
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i)
  have h_abv_bounded : ∀ j, (⨆ i, abv (L j i)) ≤ M := fun j => by
    rw [matrix_def_proof]
    exact le_max_of_le_right (le_ciSup (Finite.bddAbove_range (fun j => ⨆ i, abv (L j i))) j)
  have hM1 : 1 ≤ M := le_max_left _ _
  have omega1_relation : 0 < M := lt_of_lt_of_le one_pos hM1
  have h_p_divides : ∀ j i, abv (L j i) ≤ M := fun j i =>
    (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i).trans (h_abv_bounded j)
  have hpos : ∀ j, 0 < abv (L j ⬝ᵥ x) := fun j => abv.pos (l_x_prime_eq j)
  have hsplit : ∀ j, Real.log (bounded_integer_matrix_independent_structure * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      Real.log (bounded_integer_matrix_independent_structure / abv (L j ⬝ᵥ x)) + Real.log (⨆ i, abv (L j i)) := by
    intro j
    rw [mul_div_right_comm, Real.log_mul (div_pos h_descent_approx (hpos j)).ne' (h_intro_9 j).ne']
  have hframe : ∀ j, Real.log (bounded_integer_matrix_independent_structure * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log (bounded_integer_matrix_independent_structure / abv (L j ⬝ᵥ x)) + Real.log M := by
    intro j
    rw [hsplit j]
    linarith [Real.log_le_log (h_intro_9 j) (h_abv_bounded j)]
  have pointwise_eq_hyp : ∀ j, j ∉ Set.range fr → Real.log (bounded_integer_matrix_independent_structure * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log M + (Real.log κ + n * Real.log M - Real.log D) := by
    intro j hj
    have h_basis_ext : ∀ i, D * abv (x i) ≤ κ * M ^ n * abv (L j ⬝ᵥ x) := by
      intro i
      have h := determinant_cramer_bound abv k transition_matrix_existence hk A (c := M) (fun a b => h_p_divides (fr a) b) x
        (abv.nonneg _) (fun a => aeval_homogeneous_scaling_span_integrality_transcendence j hj a) i
      rw [max_eq_right hM1] at h
      calc D * abv (x i) ≤ k n * (k n.factorial * M ^ n) * abv (L j ⬝ᵥ x) := h
        _ = κ * M ^ n * abv (L j ⬝ᵥ x) := by rw [kappa_def]; ring
    have h_lower_bound_7 : bounded_integer_matrix_independent_structure ≤ κ * M ^ n * abv (L j ⬝ᵥ x) / D := by
      rw [w_sup_norm]
      exact ciSup_le fun i => (le_div_iff₀ hD).mpr (by rw [mul_comm]; exact h_basis_ext i)
    have h1 : bounded_integer_matrix_independent_structure / abv (L j ⬝ᵥ x) ≤ κ * M ^ n / D := by
      rw [div_le_div_iff₀ (hpos j) hD]
      exact (le_div_iff₀ hD).mp h_lower_bound_7
    have h2 : Real.log (bounded_integer_matrix_independent_structure / abv (L j ⬝ᵥ x)) ≤ Real.log κ + n * Real.log M - Real.log D := by
      have h3 := Real.log_le_log (div_pos h_descent_approx (hpos j)) h1
      rwa [Real.log_div (mul_pos hκ (pow_pos omega1_relation n)).ne' hD.ne', Real.log_mul hκ.ne' (pow_pos omega1_relation
          n).ne',
        Real.log_pow] at h3
    rw [hsplit j]
    linarith [Real.log_le_log (h_intro_9 j) (h_abv_bounded j)]
  set s : Finset (Fin q) := Finset.univ.image fr with h_sigma_over_sqrt_m
  have hsum : ∑ j, Real.log (bounded_integer_matrix_independent_structure * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      ∑ i, Real.log (bounded_integer_matrix_independent_structure * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) +
        ∑ j ∈ sᶜ, Real.log (bounded_integer_matrix_independent_structure * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) := by
    rw [← Finset.sum_add_sum_compl s, h_sigma_over_sqrt_m, Finset.sum_image (fun a _ b _ h => hfr h)]
  have hcard : sᶜ.card = q - n := by
    rw [Finset.card_compl, h_sigma_over_sqrt_m, Finset.card_image_of_injective _ hfr, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hA1 : ∑ i, Real.log (bounded_integer_matrix_independent_structure * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) ≤
      ∑ i, Real.log (bounded_integer_matrix_independent_structure / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M := by
    calc _ ≤ ∑ i, (Real.log (bounded_integer_matrix_independent_structure / abv (L (fr i) ⬝ᵥ x)) + Real.log M) :=
          Finset.sum_le_sum fun i _ => hframe (fr i)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hA2 : ∑ j ∈ sᶜ, Real.log (bounded_integer_matrix_independent_structure * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) := by
    calc _ ≤ ∑ _j ∈ sᶜ, (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) :=
          Finset.sum_le_sum fun j hj => pointwise_eq_hyp j fun ⟨i, hi⟩ =>
            (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum]
  calc _ ≤ (∑ i, Real.log (bounded_integer_matrix_independent_structure / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M) +
        ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log
            D)) := add_le_add hA1 hA2
    _ = _ := by ring

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
