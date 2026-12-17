import Proofs.hensel_lift_transcendence

section

noncomputable section
namespace bounded_height_framework.One
open Polynomial

namespace commutes_with_map

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem commutes_with_polynomial_map_op_a (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    normalized_derivative_hensel_lift_main_2 n (g.map (φ : R →+* S)) = (normalized_derivative_hensel_lift_main_2 n g).map (φ : R →+* S) := by
  ext i
  simp [normalized_derivative_hensel_lift_main_2, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem commutes_with_polynomial_map_op_b (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    companion_matrix_hensel_lift_main_2_3 n (g.map (φ : R →+* S)) = (companion_matrix_hensel_lift_main_2_3 n g).map φ := by
  ext i j
  simp only [companion_matrix_hensel_lift_main_2_3, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_map_ring_hom_commutes_with_map (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem commutes_with_polynomial_map_op_c (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    hasse_charpoly n k (g.map (φ : R →+* S)) = (hasse_charpoly n k g).map (φ : R →+* S) := by
  rw [hasse_charpoly, hasse_charpoly, commutes_with_polynomial_map_op_a, commutes_with_polynomial_map_op_b, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_map_ring_hom_commutes_with_map (φ : R →+* S) _ _

theorem commutes_with_polynomial_map_op_d (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    hasse_derivative_list n (g.map (φ : R →+* S)) = (hasse_derivative_list n g).map φ := by
  induction n generalizing g with
  | zero => simp [hasse_derivative_list]
  | succ n ih =>
    simp only [hasse_derivative_list, List.map_append, List.map_map, List.map_flatMap, commutes_with_polynomial_map_op_a, ih,
      commutes_with_polynomial_map_op_c]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem hasse_derivative_list_length_eq_factorial (n : ℕ) (g : R[X]) : (hasse_derivative_list n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [hasse_derivative_list]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (hasse_derivative_list n q).length = m := fun q => by have := ih q; omega
    simp only [hasse_derivative_list, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem commutes_with_tuple_map_op_a (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    monic_poly_from_coeffs_hensel_lift_main_2 (φ ∘ t) = (monic_poly_from_coeffs_hensel_lift_main_2 t).map (φ : R →+* S) := by
  simp [monic_poly_from_coeffs_hensel_lift_main_2, Polynomial.map_add, Polynomial.map_sum]

theorem commutes_with_tuple_map_op_b (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    reversed_hasse_list (φ ∘ t) = (reversed_hasse_list t).map φ := by
  have h2 : (-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [commutes_with_tuple_map_op_a, Polynomial.map_mul, Polynomial.map_comp]
  rw [reversed_hasse_list, reversed_hasse_list, h2, commutes_with_tuple_map_op_a, commutes_with_polynomial_map_op_d, commutes_with_polynomial_map_op_d, List.map_append]

theorem length_bound {d : ℕ} (t : Fin d → R) : (reversed_hasse_list t).length ≤
    2 * (d + 1).factorial := by
  have h1 := hasse_derivative_list_length_eq_factorial d (monic_poly_from_coeffs_hensel_lift_main_2 t)
  have h2 := hasse_derivative_list_length_eq_factorial d ((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 t).comp (1 - X))
  rw [reversed_hasse_list, List.length_append]
  omega

end commutes_with_map
end bounded_height_framework.One

end

end

section

noncomputable section
namespace bounded_height_framework.One
open Polynomial

namespace total_degree_bounds

variable {σ : Type}

def coeff_total_degree_bounded_total_degree_bounds_3 (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem coeff_total_degree_bounded_total_degree_bounds_3.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : coeff_total_degree_bounded_total_degree_bounds_3 e p) (he : e ≤ e') :
    coeff_total_degree_bounded_total_degree_bounds_3 e' p := fun i => (h i).trans he

theorem coeff_total_degree_bounded_C {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : coeff_total_degree_bounded_total_degree_bounds_3 e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem coeff_total_degree_bounded_X_pow (k : ℕ) : coeff_total_degree_bounded_total_degree_bounds_3 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem coeff_total_degree_bounded_total_degree_bounds_3.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : coeff_total_degree_bounded_total_degree_bounds_3 e p) (hq : coeff_total_degree_bounded_total_degree_bounds_3 e q) :
    coeff_total_degree_bounded_total_degree_bounds_3 e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem coeff_total_degree_bounded_total_degree_bounds_3.tag_negate {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : coeff_total_degree_bounded_total_degree_bounds_3 e p) : coeff_total_degree_bounded_total_degree_bounds_3 e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem coeff_total_degree_bounded_total_degree_bounds_3.sub_2 {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : coeff_total_degree_bounded_total_degree_bounds_3 e p) (hq : coeff_total_degree_bounded_total_degree_bounds_3 e q) :
    coeff_total_degree_bounded_total_degree_bounds_3 e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.tag_negate

theorem coeff_total_degree_bounded_total_degree_bounds_3.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : coeff_total_degree_bounded_total_degree_bounds_3 e p)
    (hq : coeff_total_degree_bounded_total_degree_bounds_3 f q) :
    coeff_total_degree_bounded_total_degree_bounds_3 (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem coeff_total_degree_bounded_finset_sum {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, coeff_total_degree_bounded_total_degree_bounds_3 e (f i)) : coeff_total_degree_bounded_total_degree_bounds_3 e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem coeff_total_degree_bounded_finset_prod {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, coeff_total_degree_bounded_total_degree_bounds_3 e (f i)) : coeff_total_degree_bounded_total_degree_bounds_3 (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_total_degree_bounded_C (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeff_total_degree_bounded_total_degree_bounds_3.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : coeff_total_degree_bounded_total_degree_bounds_3 e p) (k : ℕ) :
    coeff_total_degree_bounded_total_degree_bounds_3 (k * e) (p ^ k) := by
  simpa using coeff_total_degree_bounded_finset_prod (Finset.range k) (fun _ => p) (fun _ _ => hp)

theorem matrix_mul_total_degree_bound_total_degree_bounds_3 {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem matrix_pow_total_degree_bound_total_degree_bounds_2 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact matrix_mul_total_degree_bound_total_degree_bounds_3 _ _ ih hA i j

theorem charpoly_coeff_total_degree_bound {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : coeff_total_degree_bounded_total_degree_bounds_3 (n * e) A.charpoly := by
  have h_p_divides : ∀ i j, coeff_total_degree_bounded_total_degree_bounds_3 e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine coeff_total_degree_bounded_total_degree_bounds_3.sub_2 ?_ (coeff_total_degree_bounded_C (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (coeff_total_degree_bounded_X_pow (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine coeff_total_degree_bounded_finset_sum _ _ fun p _ => ?_
  have hp : coeff_total_degree_bounded_total_degree_bounds_3 (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using coeff_total_degree_bounded_finset_prod Finset.univ _ fun i _ => h_p_divides (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.tag_negate

theorem charpoly_natDegree_le_n {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem interpolation_natDegree_and_totalDegree {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : coeff_total_degree_bounded_total_degree_bounds_3 δ g) : (normalized_derivative_hensel_lift_main_2 n g).natDegree ≤ n ∧
        coeff_total_degree_bounded_total_degree_bounds_3 δ (normalized_derivative_hensel_lift_main_2 n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem matrix_entry_total_degree_bound {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : coeff_total_degree_bounded_total_degree_bounds_3 δ g)
    (i j : Fin n) :
    (companion_matrix_hensel_lift_main_2_3 n g i j).totalDegree ≤ δ := by
  simp only [companion_matrix_hensel_lift_main_2_3, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem hasseDeriv_preserves_hermite {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : coeff_total_degree_bounded_total_degree_bounds_3 δ g) (k : ℕ) :
    coeff_total_degree_bounded_total_degree_bounds_3 δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem iterated_hermite_degree_and_delta_bound {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : coeff_total_degree_bounded_total_degree_bounds_3 δ g) (k : ℕ) :
    (hasse_charpoly n k g).natDegree ≤ n ∧ coeff_total_degree_bounded_total_degree_bounds_3 (n * ((n + 2) * δ)) (hasse_charpoly n k g) := by
  refine ⟨charpoly_natDegree_le_n _, charpoly_coeff_total_degree_bound _ fun i j => ?_⟩
  set M := companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    matrix_entry_total_degree_bound (interpolation_natDegree_and_totalDegree hg hc).2
  have hh := hasseDeriv_preserves_hermite hc k
  have total_coeff_degree : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans total_coeff_degree
  have := matrix_pow_total_degree_bound_total_degree_bounds_2 M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem coefficient_total_degree_bound (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ hasse_derivative_list n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [hasse_derivative_list]
  | succ n ih =>
    intro s hs
    simp only [hasse_derivative_list, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := interpolation_natDegree_and_totalDegree hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := iterated_hermite_degree_and_delta_bound hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem determinant_of_variables_degree (d : ℕ) :
    (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      coeff_total_degree_bounded_total_degree_bounds_3 1 (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((coeff_total_degree_bounded_X_pow d).mono (Nat.zero_le 1)).add (coeff_total_degree_bounded_finset_sum _ _ fun i _ => ?_)
  simpa using (coeff_total_degree_bounded_C (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (coeff_total_degree_bounded_X_pow (σ := Fin d) i)

theorem alternating_composition_degree_bound (d : ℕ) :
    ((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      coeff_total_degree_bounded_total_degree_bounds_3 1 ((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : coeff_total_degree_bounded_total_degree_bounds_3 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := coeff_total_degree_bounded_X_pow (σ := Fin d) 0
    have h1 := coeff_total_degree_bounded_X_pow (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.sub_2 h1
  have hs : coeff_total_degree_bounded_total_degree_bounds_3 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := coeff_total_degree_bounded_X_pow (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.tag_negate.pow d
  have h_valuation_one : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (determinant_of_variables_degree d).1 h_valuation_one
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [monic_poly_from_coeffs_hensel_lift_main_2, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (coeff_total_degree_bounded_finset_sum _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (coeff_total_degree_bounded_C (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem determinant_expansion_total_degree (d : ℕ) :
    ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [reversed_hasse_list, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact coefficient_total_degree_bound d 1 _ (determinant_of_variables_degree d).1 (determinant_of_variables_degree d).2 f hf
  · exact coefficient_total_degree_bound d 1 _ (alternating_composition_degree_bound d).1 (alternating_composition_degree_bound d).2 f hf

end total_degree_bounds
end bounded_height_framework.One

end

end
