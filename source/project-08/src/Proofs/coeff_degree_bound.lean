module
public import Proofs.valuation_transcendence_4

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField Module
open valuation_height_bounds_4.heights_valuations_kahler (witt_polynomial_data kaehler_differential_condition_heights_valuations_kahler)

namespace primitive_polynomial_existence

def coeff_natDegree_bounded {R : Type*} [CommRing R] (p : R[X][X]) (b : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ b

variable {R : Type*} [CommRing R]

theorem coeff_natDegree_bounded.mono {p : R[X][X]} {a b : ℕ} (h : coeff_natDegree_bounded p a) (hab : a ≤ b) : coeff_natDegree_bounded p b :=
  fun i => (h i).trans hab

theorem coeff_natDegree_bounded_const (c : R[X]) : coeff_natDegree_bounded (C c) c.natDegree := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp

theorem coeff_natDegree_bounded_X : coeff_natDegree_bounded (X : R[X][X]) 0 := by
  intro i
  rw [coeff_X]
  split_ifs <;> simp

theorem coeff_natDegree_bounded_zero (b : ℕ) : coeff_natDegree_bounded (0 : R[X][X]) b := fun i => by simp

theorem coeff_natDegree_bounded_int_cast (z : ℤ) : coeff_natDegree_bounded (z : R[X][X]) 0 := by
  intro i
  rw [← C_eq_intCast, coeff_C]
  split_ifs <;> simp

theorem coeff_natDegree_bounded.add {p q : R[X][X]} {b : ℕ} (hp : coeff_natDegree_bounded p b) (hq : coeff_natDegree_bounded q b) :
    coeff_natDegree_bounded (p + q) b := fun i => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

theorem coeff_natDegree_bounded.sub_2 {p q : R[X][X]} {b : ℕ} (hp : coeff_natDegree_bounded p b) (hq : coeff_natDegree_bounded q b) :
    coeff_natDegree_bounded (p - q) b := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

theorem degree_bound_finset_sum_polynomial_degree_bounds_discriminant {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) {b : ℕ} (h : ∀ i ∈ s, coeff_natDegree_bounded (f i) b) :
    coeff_natDegree_bounded (∑ i ∈ s, f i) b := fun e => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi e

theorem coeff_natDegree_bounded.mul {p q : R[X][X]} {a b : ℕ} (hp : coeff_natDegree_bounded p a) (hq : coeff_natDegree_bounded q b) :
    coeff_natDegree_bounded (p * q) (a + b) := fun e => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem degree_bound_finset_prod_polynomial_degree_bounds_discriminant {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, coeff_natDegree_bounded (f i) (b i)) : coeff_natDegree_bounded (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (coeff_natDegree_bounded_const (1 : R[X])).mono (by simp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeff_natDegree_bounded.pow {p : R[X][X]} {a : ℕ} (hp : coeff_natDegree_bounded p a) (e : ℕ) : coeff_natDegree_bounded (p ^ e) (e * a) := by
  simpa using degree_bound_finset_prod_polynomial_degree_bounds_discriminant (Finset.range e) (fun _ => p) (fun _ => a) fun _ _ => hp

theorem degree_bound_matrix_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X][X]) {b : ℕ}
    (h : ∀ i j, coeff_natDegree_bounded (A i j) b) : coeff_natDegree_bounded A.det (Fintype.card n * b) := by
  rw [Matrix.det_apply']
  refine degree_bound_finset_sum_polynomial_degree_bounds_discriminant _ _ fun σ _ => ?_
  have H_product_rule := degree_bound_finset_prod_polynomial_degree_bounds_discriminant Finset.univ (fun i => A (σ i) i) (fun _ => b) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at H_product_rule
  simpa using (coeff_natDegree_bounded_int_cast _).mul H_product_rule

theorem nat_degree_matrix_det_bound {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  have hd := degree_bound_matrix_det (A.map C) fun i j => (coeff_natDegree_bounded_const (A i j)).mono (h i j)
  have he : (A.map C).det = C A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simpa [he] using hd 0

theorem charpoly_degree_bound_polynomial_degree_bounds_discriminant {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ b) : coeff_natDegree_bounded M.charpoly (Fintype.card n * b) := by
  refine degree_bound_matrix_det _ fun i j => ?_
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine coeff_natDegree_bounded.sub_2 ?_ ((coeff_natDegree_bounded_const _).mono (h i j))
  split_ifs
  · exact coeff_natDegree_bounded_X.mono (Nat.zero_le _)
  · exact coeff_natDegree_bounded_zero _

theorem comp_degree_bound (p : R[X][X]) (c : R[X]) {b m : ℕ} (hp : coeff_natDegree_bounded p b) (hm : p.natDegree ≤ m) :
    coeff_natDegree_bounded (p.comp (C c * X)) (b + m * c.natDegree) := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine degree_bound_finset_sum_polynomial_degree_bounds_discriminant _ _ fun e he => ?_
  have hq : coeff_natDegree_bounded (C c * X) c.natDegree := by simpa using (coeff_natDegree_bounded_const c).mul coeff_natDegree_bounded_X
  refine ((coeff_natDegree_bounded_const (p.coeff e)).mul (hq.pow e)).mono (add_le_add ?_ ?_)
  · exact (hp e)
  · exact Nat.mul_le_mul_right _ ((le_natDegree_of_mem_supp e he).trans hm)


section Reduced

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)

theorem algebraMap_aeval_gen_commutes (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

def trace_matrix : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun l l' => ((𝓑.m + 1 : ℕ) : k[X]) * 𝓑.table l l' 0

theorem trace_omega_product_eq_aeval_trace_matrix (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') = aeval (AdjoinSimple.gen k 𝓑.t) (trace_matrix 𝓑 l l') := by
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.omega_zero_eq_one, mul_one, ← algebraMap_aeval_gen_commutes, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin, trace_matrix, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
  · intro a _ ha
    rw [← algebraMap_aeval_gen_commutes, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.trace_eq_aeval_minpoly a ha, smul_zero]
  · simp

def dual_basis_matrix : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ := fun l l' => 𝓑.ω.repr (𝓑.dual l') l

theorem trace_matrix_times_dual_eq_one : (trace_matrix 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) * dual_basis_matrix 𝓑 = 1 := by
  refine Matrix.ext fun a l' => ?_
  have hsum : 𝓑.ω a * 𝓑.dual l' = ∑ l, dual_basis_matrix 𝓑 l l' • (𝓑.ω a * 𝓑.ω l) := by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.dual_basis_trace_identity a l', hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, trace_omega_product_eq_aeval_trace_matrix, Matrix.map_apply, mul_comm]

def discriminant_poly : k[X] := (trace_matrix 𝓑).det

theorem adjugate_trace_matrix_eq_smul_dual :
    (trace_matrix 𝓑).adjugate.map (aeval (AdjoinSimple.gen k 𝓑.t)) =
      aeval (AdjoinSimple.gen k 𝓑.t) (discriminant_poly 𝓑) • dual_basis_matrix 𝓑 := by
  set ψ := (aeval (AdjoinSimple.gen k 𝓑.t) : k[X] →ₐ[k] k⟮𝓑.t⟯).toRingHom
  have hadj : (trace_matrix 𝓑).adjugate.map ψ = ((trace_matrix 𝓑).map ψ).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have det_bound_divisibility : ψ (discriminant_poly 𝓑) = ((trace_matrix 𝓑).map ψ).det := by
    rw [discriminant_poly, RingHom.map_det, RingHom.mapMatrix_apply]
  change (trace_matrix 𝓑).adjugate.map ψ = ψ (discriminant_poly 𝓑) • dual_basis_matrix 𝓑
  rw [hadj, det_bound_divisibility]
  calc ((trace_matrix 𝓑).map ψ).adjugate = ((trace_matrix 𝓑).map ψ).adjugate * ((trace_matrix 𝓑).map ψ * dual_basis_matrix 𝓑) := by
        rw [show (trace_matrix 𝓑).map ψ * dual_basis_matrix 𝓑 = 1 from trace_matrix_times_dual_eq_one 𝓑, Matrix.mul_one]
    _ = ((trace_matrix 𝓑).map ψ).det • dual_basis_matrix 𝓑 := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem discriminant_poly_nonzero_for_basis : discriminant_poly 𝓑 ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (trace_matrix_times_dual_eq_one 𝓑)
  rw [Matrix.det_mul, Matrix.det_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    show (trace_matrix 𝓑).det = discriminant_poly 𝓑 from rfl, h, map_zero, zero_mul] at h1
  exact zero_ne_one h1

theorem dual_expansion_via_adjugate (l' : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (discriminant_poly 𝓑) * 𝓑.dual l' = ∑ l, aeval 𝓑.t ((trace_matrix 𝓑).adjugate l l') * 𝓑.ω l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrFun (congrFun (adjugate_trace_matrix_eq_smul_dual 𝓑) l) l'
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← algebraMap_aeval_gen_commutes, ← algebraMap_aeval_gen_commutes, h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rfl

end Reduced

section Element

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)

def auxiliary_mv_polynomial (c : 𝓑.witt_polynomial_data_index_type → k) (l : Fin (𝓑.m + 1)) : k[X] :=
  ∑ a : 𝓑.witt_polynomial_data_index_type, C (c a) * X ^ (a.2 : ℕ) * (trace_matrix 𝓑).adjugate l a.1

theorem linear_combination_expansion_polynomial_degree_bounds_discriminant (c : 𝓑.witt_polynomial_data_index_type → k) :
    aeval 𝓑.t (discriminant_poly 𝓑) * ∑ a, c a • 𝓑.s a = ∑ l, aeval 𝓑.t (auxiliary_mv_polynomial 𝓑 c l) * 𝓑.ω l := by
  simp only [auxiliary_mv_polynomial, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := dual_expansion_via_adjugate 𝓑 a.1
  calc aeval 𝓑.t (discriminant_poly 𝓑) * (c a • 𝓑.s a)
      = (algebraMap k K (c a) * 𝓑.t ^ (a.2 : ℕ)) * (aeval 𝓑.t (discriminant_poly 𝓑) * 𝓑.dual a.1) := by
        rw [valuation_height_bounds_4.heights_valuations_kahler.witt_polynomial_data.s, Algebra.smul_def]; ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        ring

def table_matrix_from_polynomials (q : Fin (𝓑.m + 1) → k[X]) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun a b => ∑ l, q l * 𝓑.table l a b

theorem omega_multiplication_table (q : Fin (𝓑.m + 1) → k[X]) (a : Fin (𝓑.m + 1)) :
    (∑ l, aeval 𝓑.t (q l) * 𝓑.ω l) * 𝓑.ω a = ∑ b, aeval 𝓑.t (table_matrix_from_polynomials 𝓑 q a b) * 𝓑.ω b := by
  simp only [table_matrix_from_polynomials, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, 𝓑.mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Element

theorem eigenvalue_from_eigenvector {A F : Type*} [CommRing A] [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (f : A →+* F) (M : Matrix n n A) (z : F) (w : n → F) (hw : w ≠ 0)
    (h : ∀ a, z * w a = ∑ b, f (M a b) * w b) : M.charpoly.eval₂ f z = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, funext fun a => ?_⟩
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero, h a]
  simp [Matrix.mulVec, dotProduct]

section Degrees

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K) {D : ℕ}

theorem table_entry_degree_bound_polynomial_degree_bounds_discriminant (hd : ∀ l, 𝓑.d l ≤ D) (l a b : Fin (𝓑.m + 1)) :
    (𝓑.table l a b).natDegree ≤ 2 * D := by
  by_cases h : 𝓑.table l a b = 0
  · simp [h]
  · have := 𝓑.hermite_degree_bound l a b h
    have := hd l
    have := hd a
    omega

theorem matrix_entry_degree_bound_polynomial_degree_bounds_discriminant (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    (trace_matrix 𝓑 l l').natDegree ≤ 2 * D := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact table_entry_degree_bound_polynomial_degree_bounds_discriminant 𝓑 hd l l' 0

theorem adjugate_entry_degree_bound (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    ((trace_matrix 𝓑).adjugate l l').natDegree ≤ (𝓑.m + 1) * (2 * D) := by
  rw [Matrix.adjugate_apply]
  refine (nat_degree_matrix_det_bound _ fun i j => ?_).trans (by rw [Fintype.card_fin])
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact matrix_entry_degree_bound_polynomial_degree_bounds_discriminant 𝓑 hd i j

theorem determinant_degree_bound_polynomial_degree_bounds_discriminant (hd : ∀ l, 𝓑.d l ≤ D) : (discriminant_poly 𝓑).natDegree ≤ (𝓑.m + 1) * (2 * D) :=
  (nat_degree_matrix_det_bound _ fun i j => matrix_entry_degree_bound_polynomial_degree_bounds_discriminant 𝓑 hd i j).trans (by rw [Fintype.card_fin])

theorem weighted_adjugate_degree_bound (hd : ∀ l, 𝓑.d l ≤ D) {J : ℕ} (hj : ∀ a : 𝓑.witt_polynomial_data_index_type, (a.2 : ℕ) ≤ J)
    (c : 𝓑.witt_polynomial_data_index_type → k) (l : Fin (𝓑.m + 1)) : (auxiliary_mv_polynomial 𝓑 c l).natDegree ≤ J + (𝓑.m + 1) * (2 * D) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (hj a)
  · exact adjugate_entry_degree_bound 𝓑 hd l a.1

theorem table_matrix_degree_bound (hd : ∀ l, 𝓑.d l ≤ D) {Q : ℕ} (q : Fin (𝓑.m + 1) → k[X])
    (hq : ∀ l, (q l).natDegree ≤ Q) (a b : Fin (𝓑.m + 1)) : (table_matrix_from_polynomials 𝓑 q a b).natDegree ≤ Q + 2 * D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_mul_le.trans (add_le_add (hq l) (table_entry_degree_bound_polynomial_degree_bounds_discriminant 𝓑 hd l a b))

theorem degree_index_bound (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ Fintype.card 𝓑.witt_polynomial_data_index_type + 1 := by
  have h : 𝓑.d l - 1 ≤ Fintype.card 𝓑.witt_polynomial_data_index_type := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := fun l => 𝓑.d l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  omega

end Degrees

end primitive_polynomial_existence

theorem main_theorem_valuation_transcendence_main : primitive_polynomial_existence := by
  intro hS hF g m
  refine ⟨m + m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) + m * (m * (2 * (g + 1))), ?_⟩
  intro k K _ _ _ _ hK hg t y ht hm hy hadj
  classical
  obtain ⟨𝓑, rfl, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hS k K hK t ht
  obtain ⟨-, h_deformation, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.witt_polynomial_data_index_type = g := by rw [← hg, hgen aeval_homogeneous_scaling_span_integrality_transcendence]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ primitive_polynomial_existence.degree_index_bound 𝓑 l
  have hj : ∀ a : 𝓑.witt_polynomial_data_index_type, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h_deformation y hy)
  set Δ := primitive_polynomial_existence.discriminant_poly 𝓑 with delta_def
  set M := primitive_polynomial_existence.table_matrix_from_polynomials 𝓑 (primitive_polynomial_existence.auxiliary_mv_polynomial 𝓑 c) with matrix_def_proof
  set G₀ := M.charpoly.comp (C Δ * X) with h_union_set
  have hΔ : Δ ≠ 0 := primitive_polynomial_existence.discriminant_poly_nonzero_for_basis 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, primitive_polynomial_existence.linear_combination_expansion_polynomial_degree_bounds_discriminant, primitive_polynomial_existence.omega_multiplication_table]
  have hχ := primitive_polynomial_existence.eigenvalue_from_eigenvector (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _ (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.omega_zero_eq_one] using congrFun h 0) hz
  have bounded_integral_power_and_root : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_union_set, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_nat_degree_4 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_union_set, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_C_mul_X Δ hΔ,
      mul_one]
  have h_g0_ne_zero : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at h_nat_degree_4
    omega
  have hcont : G₀.content ≠ 0 := fun h => h_g0_ne_zero (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [bounded_integral_power_and_root] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, h_nat_degree_4]
    omega
  · rw [natDegree_primPart, h_nat_degree_4, hm]
  · rw [natDegree_primPart, h_nat_degree_4]
    omega
  · have co_intertwining : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at co_intertwining
        exact (mul_eq_zero.1 co_intertwining.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [co_intertwining, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      primitive_polynomial_existence.table_matrix_degree_bound 𝓑 hd _
        (primitive_polynomial_existence.weighted_adjugate_degree_bound 𝓑 hd hj c) a b
    have has_compact_support := primitive_polynomial_existence.charpoly_degree_bound_polynomial_degree_bounds_discriminant M hM
    rw [Fintype.card_fin] at has_compact_support
    have hG := primitive_polynomial_existence.comp_degree_bound M.charpoly Δ has_compact_support
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) i
    have hypothesis_ref : Δ.natDegree ≤ (𝓑.m + 1) * (2 * (g + 1)) := primitive_polynomial_existence.determinant_degree_bound_polynomial_degree_bounds_discriminant 𝓑 hd
    calc (G₀.coeff i).natDegree
        ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) + (𝓑.m + 1) * Δ.natDegree := hG
      _ ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) +
            (𝓑.m + 1) * ((𝓑.m + 1) * (2 * (g + 1))) := by gcongr
      _ ≤ _ := by
        rw [add_assoc (𝓑.m + 1)]
        exact Nat.le_add_left _ _

end bounded_height_framework.valuation_transcendence_main
