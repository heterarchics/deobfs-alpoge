import Proofs.rational_span_characterization
import Proofs.exp_conjugation_automorphism
import Proofs.spectral_diophantine_framework

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Top.U
open Matrix Module almost_complex_lattice_automorphic.L NormedSpace
variable {n m k : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {L'' : structure_alt_jac k}

theorem alternating_bilinear_jacobi_classification {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (a : ∀ x y, B x y = -B y x) (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) :
    ∃ (L : structure_alt_jac (finrank ℚ V)) (e : V ≃ₗ[ℚ] vec_2 (finrank ℚ V) ℚ), ∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y := by
  let b₀ := finBasis ℚ V
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin (finrank ℚ V) × Fin (finrank ℚ V) × Fin (finrank ℚ V) => b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1)
  have d0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
  choose c hc using h
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] sq_matrix (finrank ℚ V) ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have boolean_component_weight : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => (hc (i, k, j)).trans (zsmul_eq_mul _ _)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin (finrank ℚ V))
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, boolean_component_weight, boolean_component_weight, boolean_component_weight, boolean_component_weight, boolean_component_weight, ← map_sub, j]
  · rw [← boolean_component_weight, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]

theorem energy_vector : diagonal_matrix_factorization := fun 𝔤 _ _ _ =>
  ⟨_, alternating_bilinear_jacobi_classification (LinearMap.mk₂ ℚ (fun x y : 𝔤 => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul) (fun x y => (lie_skew x y).symm)
    fun x y z => (lie_lie x y z).symm⟩

section
variable (R : Type) [Field R] [CharZero R]
def map_int_poly_to_rat {a b : Type} (α : Matrix a b ℚ) : Matrix a b R := α.map (Rat.cast : ℚ → R)
def p_adic_val (x : vec_2 n ℚ) : vec_2 n R := fun i => x i
variable {R}
theorem matrix_map_rat_cast_mul (α : Matrix (Fin k) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) : map_int_poly_to_rat R (α * β) = map_int_poly_to_rat R α * map_int_poly_to_rat R β :=
  Matrix.map_mul (f := Rat.castHom R)
theorem matrix_map_rat_cast_one : map_int_poly_to_rat R (1 : sq_matrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_rat_cast_zero : map_int_poly_to_rat R (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem matrix_rat_cast_sum {ι : Type} [Fintype ι] (f : ι → Matrix (Fin m) (Fin n) ℚ) : map_int_poly_to_rat R (∑ i, f i) = ∑ i, map_int_poly_to_rat R (f i) :=
  Matrix.ext fun a b => by simp [map_int_poly_to_rat, Matrix.sum_apply]
theorem matrix_rat_cast_vec_mul (α : Matrix (Fin m) (Fin n) ℚ) (x : vec_2 n ℚ) : map_int_poly_to_rat R α *ᵥ p_adic_val R x = p_adic_val R (α *ᵥ x) :=
  funext fun i => by simp [map_int_poly_to_rat, p_adic_val, mulVec, dotProduct]
theorem ad_commutes_with_cast (x : vec_2 n ℚ) : ad L R (p_adic_val R x) = map_int_poly_to_rat R (ad L ℚ x) := Matrix.ext fun i j => by simp [ad, map_int_poly_to_rat, p_adic_val, Matrix.sum_apply]
theorem gen {a b c : ℕ} {A : Matrix (Fin a) (Fin n) ℚ} {B : Matrix (Fin n) (Fin b) ℚ} {S : Matrix (Fin n) (Fin c) ℚ}
    {A' : Matrix (Fin a) (Fin m) ℚ} {B' : Matrix (Fin m) (Fin b) ℚ} {S' : Matrix (Fin m) (Fin c) ℚ}
    (h : ∀ x, A * ad L ℚ (S *ᵥ x) * B = A' * ad L' ℚ (S' *ᵥ x) * B') (y : vec_2 c R) :
    map_int_poly_to_rat R A * ad L R (map_int_poly_to_rat R S *ᵥ y) * map_int_poly_to_rat R B = map_int_poly_to_rat R A' * ad L' R (map_int_poly_to_rat R S' *ᵥ y) * map_int_poly_to_rat R B' := by
  induction ((span_rational_characterization (U := ⊤)).2 fun _ => trivial : y ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    have := congrArg (map_int_poly_to_rat R) (h x)
    simp only [matrix_map_rat_cast_mul, ← ad_commutes_with_cast, ← matrix_rat_cast_vec_mul] at this
    exact this
  | zero => simp [ad_zero_simultaneous_diagonalization_lie]
  | add x z _ _ a b => simp only [mulVec_add, ad_additive_adjoint_structure_constants, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => simp only [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, a]

variable (L L') in
def intertwines_ad {R : Type} [CommRing R] (α : Matrix (Fin m) (Fin n) R) : Prop := ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α
variable (R) in
theorem intertwines_ad.bounded_of_le {α : Matrix (Fin m) (Fin n) ℚ} (h : intertwines_ad L L' α) : intertwines_ad L L' (map_int_poly_to_rat R α) := fun y => by
  simpa only [matrix_map_rat_cast_one, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
    gen (R := R) (L := L) (L' := L') (A := α) (S := 1) (B := 1) (A' := 1) (S' := α) (B' := α) (fun x => by simpa using h x) y
omit [CharZero R] in
theorem intertwines_ad.commutator_x {α : Matrix (Fin m) (Fin n) R} (h : intertwines_ad L L' α) (x y) : α *ᵥ ad L R x *ᵥ y = ad L' R (α *ᵥ x) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
omit [CharZero R] in
theorem intertwines_ad.mul {α : Matrix (Fin m) (Fin n) R} {β : Matrix (Fin k) (Fin m) R} (h : intertwines_ad L L' α) (h' : intertwines_ad L' L'' β) :
    intertwines_ad L L'' (β * α) := fun x => by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, mulVec_mulVec]

variable (L L') in
structure theta_function_properties_trace_identities_and_valuation_bounds {R : Type} [CommRing R] (ι : Matrix (Fin n) (Fin m) R) (π : Matrix (Fin m) (Fin n) R) : Prop where
  one : π * ι = 1
  inc : ∀ a, ad L R (ι *ᵥ a) = ι * ad L' R a * π
  existence_of_commuting_projection : intertwines_ad L L' π
variable (R) in
theorem theta_function_properties_trace_identities_and_valuation_bounds.bounded_of_le {ι : Matrix (Fin n) (Fin m) ℚ} {π} (h : theta_function_properties_trace_identities_and_valuation_bounds L L' ι π) : theta_function_properties_trace_identities_and_valuation_bounds L L' (map_int_poly_to_rat R ι) (map_int_poly_to_rat R π) :=
  ⟨by rw [← matrix_map_rat_cast_mul, h.one, matrix_map_rat_cast_one], fun y => by
    simpa only [matrix_map_rat_cast_one, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
      gen (R := R) (L := L) (L' := L') (A := 1) (S := ι) (B := 1) (A' := ι) (S' := 1) (B' := π) (fun x => by simpa using h.inc x) y,
    h.existence_of_commuting_projection.bounded_of_le R⟩
end

namespace theta_function_properties_trace_identities_and_valuation_bounds
variable {R : Type} [Field R] {ι : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R} (h : theta_function_properties_trace_identities_and_valuation_bounds L L' ι π)
include h
theorem iInf_mem_x (a) : π *ᵥ ι *ᵥ a = a := by rw [mulVec_mulVec, h.one, one_mulVec]
theorem log_house : intertwines_ad L' L ι := fun a => by rw [h.inc, Matrix.mul_assoc, h.one, Matrix.mul_one]
theorem inverse_map_roundtrip (x) : ad L R x * ι = ι * ad L' R (π *ᵥ x) := ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, h.inc, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_neg, mulVec_mulVec]
theorem span_eps_image : ιᵀ * transpose_relation L R = transpose_relation L' R * π := by
  have : ∀ u v, u ⬝ᵥ (ιᵀ * transpose_relation L R) *ᵥ v = u ⬝ᵥ (transpose_relation L' R * π) *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_trace_bilinear_form, ← mulVec_mulVec, ad_trace_bilinear_form, h.inc, Matrix.mul_assoc,
      h.existence_of_commuting_projection, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one, Matrix.one_mul]
  exact Matrix.ext fun i j => by simpa using this (Pi.single i 1) (Pi.single j 1)
theorem nat_poly_bound_growth_bound_predicates (x) (s : ℕ) : π * ad L R x ^ s = ad L' R (π *ᵥ x) ^ s * π := by
  induction s with
  | zero => simp
  | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h.existence_of_commuting_projection, pow_succ, Matrix.mul_assoc]
theorem neg_j_times_tau (x) : ιᵀ * -(transpose_relation L R * left_mult_conjugation L x) = -(transpose_relation L' R * left_mult_conjugation L' (π *ᵥ x)) * π := by
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h.span_eps_image, Matrix.mul_assoc, Matrix.mul_assoc, left_mult_conjugation, left_mult_conjugation, Matrix.mul_add π,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h.nat_poly_bound_growth_bound_predicates, Matrix.mul_one, Matrix.one_mul]
end theta_function_properties_trace_identities_and_valuation_bounds

theorem theta_function_properties_trace_identities_and_valuation_bounds.scaled_y0 {ι : Matrix (Fin n) (Fin m) ℝ} {π} (h : theta_function_properties_trace_identities_and_valuation_bounds L L' ι π) {y : vec_2 n ℝ} (a : y ∈ special_mu_set L) : π *ᵥ y ∈ special_mu_set L' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (· * ι) (h.nat_poly_bound_growth_bound_predicates y 3)
    simp only [a.1, Matrix.mul_neg, h.existence_of_commuting_projection y, Matrix.neg_mul, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
    exact this.symm
  · have := a.2.conjTranspose_mul_mul_same (B := ι) (Function.LeftInverse.injective h.iInf_mem_x)
    change (ιᵀ * -(transpose_relation L ℝ * left_mult_conjugation L y) * ι).PosDef at this
    rwa [h.neg_j_times_tau, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
theorem kernel_decomposition_via_partition {κ : Type} [Fintype κ] {m : κ → ℕ} {L' : ∀ j, structure_alt_jac (m j)} {ι : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {π : ∀ j, Matrix (Fin (m j)) (Fin n) ℝ} (h : ∀ j, theta_function_properties_trace_identities_and_valuation_bounds L (L' j) (ι j) (π j)) (e : ∑ j, ι j * π j = 1) {y : vec_2 n ℝ}
    (a : ∀ j, π j *ᵥ y ∈ special_mu_set (L' j)) : y ∈ special_mu_set L := by
  refine ⟨?_, ?_⟩
  · rw [← one_mul (_ ^ 3), ← one_mul (-ad L ℝ y), ← e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, (h j).nat_poly_bound_growth_bound_predicates, (a j).1, Matrix.mul_assoc, Matrix.mul_neg (π j), (h j).existence_of_commuting_projection, Matrix.neg_mul]
  · have q : -(transpose_relation L ℝ * left_mult_conjugation L y) = ∑ j, (π j)ᴴ * -(transpose_relation (L' j) ℝ * left_mult_conjugation (L' j) (π j *ᵥ y)) * π j := by
      rw [← one_mul (-(transpose_relation L ℝ * _)), ← transpose_one, ← e, transpose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_mul, Matrix.mul_assoc, (h j).neg_j_times_tau, Matrix.mul_assoc]; rfl
    change (-(transpose_relation L ℝ * left_mult_conjugation L y)).PosDef
    have s := fun j => (a j).2.posSemidef.conjTranspose_mul_mul_same (π j)
    rw [q, posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_sum _ fun j _ => s j).1, fun v v0 => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, π j *ᵥ v ≠ 0 := not_forall.1 fun z => v0 (by
      rw [← one_mulVec v, ← e, sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, z, mulVec_zero])
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s i).dotProduct_mulVec_nonneg v) ⟨j, Finset.mem_univ j, ?_⟩
    have := (a j).2.dotProduct_mulVec_pos hj
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this

theorem linear_map_preserves_solution_set {α : Matrix (Fin m) (Fin n) ℝ} (h : ∀ y ∈ special_mu_set L, α *ᵥ y ∈ special_mu_set L') {J y : vec_2 n ℝ} (b : y ∈ affine_set L J) :
    α *ᵥ y ∈ affine_set L' (α *ᵥ J) :=
  (isPreconnected_connectedComponentIn.image α.mulVec (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
    ⟨J, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩), rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact h u (connectedComponentIn_subset _ _ hu)) ⟨y, b, rfl⟩

open scoped Matrix.Norms.Operator in
theorem matrix_intertwines_exp {φ : Matrix (Fin m) (Fin n) ℝ} {A : sq_matrix n ℝ} {B : sq_matrix m ℝ} (h : φ * A = B * φ) : φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Matrix.addMonoidHomMulLeft φ) (continuous_const.matrix_mul continuous_id)
  have b := (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)
  refine a.unique (b.congr_fun ?_)
  intro s
  simp [p]
theorem intertwines_ad.good_dim (hc : Lie.main_structural_properties) {α : Matrix (Fin m) (Fin n) ℝ} (h : intertwines_ad L L' α) {J y : vec_2 n ℝ} (a : α *ᵥ J ∈ special_mu_set L') (b : y ∈ affine_set L J) :
    α *ᵥ y ∈ affine_set L' (α *ᵥ J) := by
  obtain ⟨Y, -, -, rfl⟩ := (hc n L J (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩)).2.2.2.2.2.1 y b
  rw [mulVec_mulVec, matrix_intertwines_exp (h Y), ← mulVec_mulVec]
  exact exp_ad_preserves_set _ (mem_connectedComponentIn a)
end almost_complex_lattice_automorphic.Top.U
