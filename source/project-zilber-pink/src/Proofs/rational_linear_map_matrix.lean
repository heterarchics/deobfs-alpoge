import Proofs.representation_lift_maps
import Proofs.intertwining_subalgebra
import Proofs.matrix_embedding_lattice
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.affine_map_intertwining
open Matrix Finset matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero Pair)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation)
variable {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {b c d m : ℕ}
theorem gcd_in_span_bound {κ : Type} [Fintype κ] {W : Submodule R (κ → R)} {x : κ → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, (fun i => (φ (x i) : R)) ∈ W) : x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ R
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : R) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem matrix_submodule_membership_via_Q_linear_maps (W : Submodule R (Matrix (Fin b) (Fin c) R)) {X : Matrix (Fin b) (Fin c) R} (h : ∀ φ : R →ₗ[ℚ] ℚ, map_int_poly_to_rat R (X.map φ) ∈ W) : X ∈ W :=
  gcd_in_span_bound (W := W.comap (LinearEquiv.curry R R _ _).toLinearMap) (x := fun i : Fin b × Fin c => X i.1 i.2) h
theorem pm (φ : R →ₗ[ℚ] ℚ) (x : R) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_matrix_mul_rational_right (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin c) (Fin d) ℚ) : (X * map_int_poly_to_rat R A).map φ = X.map φ * A :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, map_int_poly_to_rat, map_sum, mul_comm (X i _), pm, mul_comm (φ _)]
theorem map_matrix_mul_rational_left (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin d) (Fin b) ℚ) : (map_int_poly_to_rat R A * X).map φ = A * X.map φ :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, map_int_poly_to_rat, map_sum, pm]
theorem map_vec_mul_rational (φ : R →ₗ[ℚ] ℚ) (x : vec_2 b R) (A : Matrix (Fin d) (Fin b) ℚ) : φ ∘ (map_int_poly_to_rat R A *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_apply, map_int_poly_to_rat, map_sum, pm]
theorem commute_map_rational_affine_map_intertwining (φ : R →ₗ[ℚ] ℚ) {X : sq_matrix m R} {A : sq_matrix m ℚ} (h : X * map_int_poly_to_rat R A = map_int_poly_to_rat R A * X) : X.map φ * A = A * X.map φ := by
  rw [← map_matrix_mul_rational_right, h, map_matrix_mul_rational_left]
variable (R) in
def to_rat_alg_hom : sq_matrix m ℚ →ₐ[ℚ] sq_matrix m R := (Algebra.ofId ℚ R).mapMatrix
theorem ofR_eq_algebra_map_matrix (A : sq_matrix m ℚ) : map_int_poly_to_rat R A = to_rat_alg_hom R A := rfl
theorem map_ring_hom_ofR (τ : R →+* R') (A : Matrix (Fin b) (Fin c) ℚ) : (map_int_poly_to_rat R A).map τ = map_int_poly_to_rat R' A := Matrix.ext fun _ _ => map_ratCast τ _
theorem ofR_adjoin_mem {a x : sq_matrix m ℚ} (h : x ∈ Algebra.adjoin ℚ {a}) : map_int_poly_to_rat R x ∈ Algebra.adjoin R {map_int_poly_to_rat R a} :=
  Algebra.adjoin_le (S := ((Algebra.adjoin R {map_int_poly_to_rat R a}).restrictScalars ℚ).comap (to_rat_alg_hom R)) (Set.singleton_subset_iff.2
    (Algebra.self_mem_adjoin_singleton R _)) h
theorem map_adjoin_mem_rational (φ : R →ₗ[ℚ] ℚ) {a : sq_matrix m ℚ} {x : sq_matrix m R} (h : x ∈ Algebra.adjoin R {map_int_poly_to_rat R a}) : x.map φ ∈ Algebra.adjoin ℚ {a} := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [Polynomial.aeval_eq_sum_range, show ∀ x : sq_matrix m R, x.map φ = φ.mapMatrix x from fun _ => rfl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [ofR_eq_algebra_map_matrix, ← map_pow, show φ.mapMatrix (P.coeff i • to_rat_alg_hom R (a ^ i)) = φ (P.coeff i) • a ^ i from Matrix.ext fun _ _ =>
    (congrArg φ (mul_comm _ _)).trans ((pm φ _ _).trans (mul_comm _ _))]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) _) _
theorem adjoin_sq_subset_adjoin {S A : Type} [CommRing S] [Ring A] [Algebra S A] {a x : A} (h : x ∈ Algebra.adjoin S {a * a}) : x ∈ Algebra.adjoin S {a} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton S a) (Algebra.self_mem_adjoin_singleton S a))) h
theorem transpose_psy_adjoin_sq {S : Type} [CommRing S] {ψ a x : sq_matrix m S} (s : aᵀ * ψ = -(ψ * a)) (h : x ∈ Algebra.adjoin S {a * a}) : xᵀ * ψ = ψ * x := by
  induction h using Algebra.adjoin_induction with
  | mem x h => rw [h, transpose_mul, mul_assoc, s, mul_neg, ← mul_assoc, s, neg_mul, neg_neg, mul_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ u v => rw [transpose_add, add_mul, mul_add, u, v]
  | mul x y p q u v => rw [transpose_mul, mul_assoc, u, ← mul_assoc, v, mul_assoc, commute_with_adjoin_element (commute_with_adjoin_element rfl p).symm q]
variable (R) in
def linear_combination_ofR (ρ : Fin b → sq_matrix m ℚ) : vec_2 b R →ₗ[R] sq_matrix m R := Fintype.linearCombination R fun k => map_int_poly_to_rat R (ρ k)
section
variable (ρ : Fin b → sq_matrix m ℚ)
theorem linear_combination_ofR_apply (u : vec_2 b R) : linear_combination_ofR R ρ u = ∑ k, u k • map_int_poly_to_rat R (ρ k) := rfl
theorem ofR_sum_eq_linear_combination (x : vec_2 b ℚ) : map_int_poly_to_rat R (∑ k, x k • ρ k) = linear_combination_ofR R ρ (p_adic_val R x) := Matrix.ext fun i j => by simp [linear_combination_ofR_apply, map_int_poly_to_rat, p_adic_val, Matrix.sum_apply]
theorem map_linear_combination (φ : R →ₗ[ℚ] ℚ) (u : vec_2 b R) : (linear_combination_ofR R ρ u).map φ = ∑ k, φ (u k) • ρ k := Matrix.ext fun i j => by
  simp [linear_combination_ofR_apply, map_int_poly_to_rat, Matrix.sum_apply, mul_comm (u _), pm, mul_comm (φ _)]
theorem equivariant_map_ring_hom (τ : R →+* R') (u : vec_2 b R) : (linear_combination_ofR R ρ u).map τ = linear_combination_ofR R' ρ (τ ∘ u) := Matrix.ext fun i j => by simp [linear_combination_ofR_apply, map_int_poly_to_rat, Matrix.sum_apply]
theorem equivariant_single_basis (k) : linear_combination_ofR R ρ (Pi.single k 1) = map_int_poly_to_rat R (ρ k) := by simp [linear_combination_ofR]
theorem equivariant_mul_vec_expand (S : Matrix (Fin b) (Fin c) R) (x : vec_2 c R) : linear_combination_ofR R ρ (S *ᵥ x) = ∑ k, x k • linear_combination_ofR R ρ (Sᵀ k) := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [mulVec, dotProduct, mul_comm]
variable {ρ} in
theorem linear_combination_of_evaluations {ρ' : Fin c → sq_matrix d ℚ} {W : Matrix (Fin m) (Fin d) R} {S : Matrix (Fin b) (Fin c) R}
    (h : ∀ k, W * map_int_poly_to_rat R (ρ' k) = linear_combination_ofR R ρ (Sᵀ k) * W) (x : vec_2 c R) : W * linear_combination_ofR R ρ' x = linear_combination_ofR R ρ (S *ᵥ x) * W := by
  simp only [equivariant_mul_vec_expand, linear_combination_ofR_apply ρ', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
variable (R) in
def has_transition : Subalgebra R (sq_matrix b R × sq_matrix m R) where
  carrier := {x | ∀ u, linear_combination_ofR R ρ (x.1 *ᵥ u) = x.2 * linear_combination_ofR R ρ u}
  mul_mem' {x y} p q u := by rw [Prod.fst_mul, Prod.snd_mul, ← mulVec_mulVec, p, q, mul_assoc]
  add_mem' {x y} p q u := by rw [Prod.fst_add, Prod.snd_add, add_mulVec, map_add, p, q, add_mul]
  algebraMap_mem' r u := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {ρ} in
theorem equivariant_subalgebra_map (τ : R →+* R') {X Y} (h : (X, Y) ∈ has_transition R ρ) : (X.map τ, Y.map τ) ∈ has_transition R' ρ := fun u => by
  rw [equivariant_mul_vec_expand, linear_combination_ofR_apply, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← map_ring_hom_ofR τ, ← Matrix.map_mul, ← equivariant_single_basis, ← h, equivariant_map_ring_hom, mulVec_single_one]; rfl
variable {ρ} in
theorem equivariant_cancellation {B : Fin b → sq_matrix m ℚ} (h : ∑ k, ρ k * B k = 1) {x y : sq_matrix m R} (e : ∀ u, x * linear_combination_ofR R ρ u = y * linear_combination_ofR R ρ u) : x = y := by
  rw [← mul_one x, ← mul_one y, ← matrix_map_rat_cast_one, ← h]
  simp only [matrix_rat_cast_sum, matrix_map_rat_cast_mul, mul_sum, ← mul_assoc, ← equivariant_single_basis, e]
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ} {y v : vec_2 D.n ℝ}
theorem linear_map_preserves_membership (φ : R →ₗ[ℚ] ℚ) {X : sq_matrix D.n R} (h : X ∈ compose_single D.L R) : X.map φ ∈ commutant_of_lie_element D := fun x => commute_map_rational_affine_map_intertwining φ (ad_commutes_with_cast (R := R) x ▸ mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h _)
theorem bilinear_form_equality (h : eigenvector_equation D.L y v) (u) : u ⬝ᵥ D.real_quadratic_operator y *ᵥ v = u ⬝ᵥ transpose_relation D.L ℝ *ᵥ v := by rw [bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, h, mulVec_neg, dotProduct_neg, neg_neg]
theorem predicates_coincide_on_domain (h : y ∈ D.X) : v ∈ D.pp y ↔ eigenvector_equation D.L y v := ⟨fun k => anti_commutation_iff.2 (ad_y_squared_neg_one h k), fun k => ⟨-_, (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (anti_commutation_iff.1 k))⟩⟩
theorem q_ne_zero_real {T : sq_matrix D.n ℝ} {r : vec_2 D.n ℝ →ₗ[ℝ] sq_matrix m ℝ} (commutator_x : ∀ x y, r (ad D.L ℝ x *ᵥ y) = r x * r y - r y * r x) {E ζ : sq_matrix m ℝ} (l : ℝ)
    (exp_decay_factor : E * E = E) (c_i_in_E : ∀ x, T *ᵥ x = x → Commute (r x) E) (n_param : ∀ x, Commute (r x) ζ) (derivative_bound : Commute E ζ) {𝔭 : Set (vec_2 D.n ℝ)}
    (j : ((l • r y + ζ) * E) ^ 3 = -((l • r y + ζ) * E)) {y'} (m : y' ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) 𝔭 𝔭))
    (f : T *ᵥ y = y) (f' : T *ᵥ y' = y') (h : ∀ v ∈ 𝔭, T *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0) :
    ∃ q : ℚ, l ^ 2 * (r y' * r y * E).trace = q := by
  have k : ∀ X, (∀ v ∈ 𝔭, Commute (r v) X) → Commute (r y') X ∧ (r y' * X).trace = 0 := fun X c => by
    clear f' h
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, p, w, q, rfl⟩ := m
      rw [commutator_x, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, ← (c v p).eq, mul_assoc, sub_self]
      exact ⟨((c v p).mul_left (c w q)).sub_left ((c w q).mul_left (c v p)), rfl⟩
    | zero => simp
    | add x y _ _ u v => rw [map_add, add_mul, trace_add, u.2, v.2]; exact ⟨u.1.add_left v.1, add_zero _⟩
    | smul c x _ u => rw [map_smul, smul_mul_assoc, trace_smul, u.2]; exact ⟨u.1.smul_left c, smul_zero _⟩
  have c1 : ∀ v ∈ 𝔭, Commute (r v) ((l • r (y - y') + ζ) * E) := fun v p => (((show Commute (r v) (r (y - y')) from sub_eq_zero.1 (by
    rw [← commutator_x, (h v p).2, map_zero])).smul_right l).add_right (n_param v)).mul_right (c_i_in_E v (h v p).1)
  have c2 : Commute E ((l • r (y - y') + ζ) * E) :=
    (((c_i_in_E _ (by rw [mulVec_sub, f, f'])).symm.smul_right l).add_right derivative_bound).mul_right (.refl E)
  have e1 : (l • r y + ζ) * E - (l • r (y - y') + ζ) * E = l • (r y' * E) := by
    rw [← sub_mul, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_cancel, smul_mul_assoc]
  refine (trace_rationality_condition (eq_add_of_sub_eq e1 ▸ (((k _ c1).1.mul_left c2).smul_left l).add_left (.refl _)) j fun i => by
    rw [e1, smul_mul_assoc, mul_assoc, trace_smul, (k _ fun v p => (c_i_in_E v (h v p).1).mul_right ((c1 v p).pow_right i)).2, smul_zero]).imp
    fun q e => ?_
  rw [← e, e1, smul_mul_assoc, mul_assoc _ E, ← mul_assoc E, (((c_i_in_E y f).symm.smul_right l).add_right derivative_bound).eq, mul_assoc _ E, exp_decay_factor, add_mul, mul_add,
    trace_smul, trace_add, (k _ fun v p => (n_param v).mul_right (c_i_in_E v (h v p).1)).2, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_smul, pow_two, mul_assoc (r y'), smul_eq_mul]
variable (p : Pair D m ρ ψ a z t e)
include p
theorem equivariant_bracket_commutator (x y : vec_2 D.n R) : linear_combination_ofR R ρ (ad D.L R x *ᵥ y) = linear_combination_ofR R ρ x * linear_combination_ofR R ρ y - linear_combination_ofR R ρ y * linear_combination_ofR R ρ x := ad_commutator_expansion _ (fun i j => by
  simpa only [ofR_eq_algebra_map_matrix, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (to_rat_alg_hom R) (p.lie i j).1) x y
omit p in
theorem anti_commute_lift {x : sq_matrix m ℚ} (h : xᵀ * ψ + ψ * x = 0) : (map_int_poly_to_rat R x)ᵀ * map_int_poly_to_rat R ψ = -(map_int_poly_to_rat R ψ * map_int_poly_to_rat R x) := eq_neg_of_add_eq_zero_left (by
  have := congrArg (to_rat_alg_hom R) h
  rwa [map_add, map_mul, map_mul, map_zero] at this)
theorem equivariant_anti_commutes_psi (x : vec_2 D.n R) : (linear_combination_ofR R ρ x)ᵀ * map_int_poly_to_rat R ψ = -(map_int_poly_to_rat R ψ * linear_combination_ofR R ρ x) := by
  simp only [linear_combination_ofR_apply, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg,
    fun k => anti_commute_lift (R := R) (p.lie k k).2.1]
theorem equivariant_commutes_a (x : vec_2 D.n R) : Commute (linear_combination_ofR R ρ x) (map_int_poly_to_rat R a) := linear_combination_ofR_apply ρ x ▸ Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm (to_rat_alg_hom R)) _
theorem hat : ∃ ω ∈ commutant_of_lie_element D, (map_int_poly_to_rat R ω, map_int_poly_to_rat R a * map_int_poly_to_rat R a) ∈ has_transition R ρ ∧ ∀ X ∈ compose_single D.L R, ∃ Y ∈ Algebra.adjoin R {map_int_poly_to_rat R a * map_int_poly_to_rat R a}, (X, Y) ∈ has_transition R ρ := by
  obtain ⟨ω, c, h, k⟩ := p.cm.2.2.2.2.2.2
  have : (map_int_poly_to_rat R ω, map_int_poly_to_rat R a * map_int_poly_to_rat R a) ∈ has_transition R ρ := fun u => by
    rw [equivariant_mul_vec_expand, linear_combination_ofR_apply, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, ← matrix_map_rat_cast_mul, ← matrix_map_rat_cast_mul, ← h, ofR_sum_eq_linear_combination]; rfl
  refine ⟨ω, c, this, fun X m => ?_⟩
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (matrix_submodule_membership_via_Q_linear_maps (Algebra.adjoin R {map_int_poly_to_rat R ω}).toSubmodule fun φ => ofR_adjoin_mem (k (linear_map_preserves_membership φ m)))
  exact ⟨_, Polynomial.aeval_mem_adjoin_singleton _ _, eval_pair_in_subalgebra this P⟩
theorem matrix_mul_vec_eq_iff_commute (i) (u : vec_2 D.n R) : map_int_poly_to_rat R (t i) *ᵥ u = u ↔ Commute (linear_combination_ofR R ρ u) (map_int_poly_to_rat R (e i)) :=
  have k := (p.inv i).2.2.2.2.2.2
  ⟨fun h => gcd_in_span_bound (W := LinearMap.eqLocus (LinearMap.mulRight R (map_int_poly_to_rat R (e i)) ∘ₗ linear_combination_ofR R ρ) (LinearMap.mulLeft R (map_int_poly_to_rat R (e i)) ∘ₗ linear_combination_ofR R ρ)) fun φ =>
    (ofR_sum_eq_linear_combination (R := R) ρ (φ ∘ u) ▸ Commute.map ((k (φ ∘ u)).1 (by rw [← map_vec_mul_rational, h])) (to_rat_alg_hom R) : Commute (linear_combination_ofR R ρ _) _),
  fun h => gcd_in_span_bound (W := LinearMap.eqLocus (map_int_poly_to_rat R (t i)).mulVecLin .id) fun φ => (matrix_rat_cast_vec_mul _ _).trans (congrArg (p_adic_val R) ((k (φ ∘ u)).2
    (map_linear_combination ρ φ u ▸ commute_map_rational_affine_map_intertwining φ h)))⟩
theorem trace_ratio_is_rational (hy : y ∈ D.X) (f : ∀ i, integrality_conditions_main (t i) y = y) : ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v →
    (linear_map_from_basis ρ v ^ 2 * over_morphism_component_properties (e i)).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := by
  by_cases o : ∀ i, ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v → v = 0
  · exact ⟨1, one_pos, fun i v a b => by simp [o i v a b, linear_map_from_basis]⟩
  push Not at o
  obtain ⟨i, v₀, a0, index_three, c0⟩ := o
  obtain ⟨q, q0, h⟩ := p.prop
  suffices ∃ q' : ℚ, q = q' by obtain ⟨q, rfl⟩ := this; exact ⟨q, Rat.cast_pos.1 q0, fun i => h i y hy (f i)⟩
  replace h : ∀ v ∈ D.pp y, over_morphism_component_properties (t i) *ᵥ v = v → (linear_combination_ofR ℝ ρ v ^ 2 * over_morphism_component_properties (e i)).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := h i y hy (f i)
  let 𝔭 := D.pp y ⊓ LinearMap.eqLocus (over_morphism_component_properties (t i)).mulVecLin .id
  have hT : parabolic_automorphism_structure D.L (over_morphism_component_properties (t i)) := hom_equivariance_of_ad (p.inv i).1.2.2
  have hθ := left_mult_matrix_is_invertible (X_mem_domain_of_L hy).1
  have successor_x : over_morphism_component_properties (t i) *ᵥ y = y := f i
  have s : ∀ c, left_mult_conjugation D.L y *ᵥ c = c → over_morphism_component_properties (t i) *ᵥ c = c → ∀ v ∈ 𝔭, ad D.L ℝ v *ᵥ c ∈ 𝔭 := fun c a b v m =>
    ⟨(predicates_coincide_on_domain hy).2 ((hθ.commutator_x _ _).trans (by rw [a, (predicates_coincide_on_domain hy).1 m.1, ad_negation_simultaneous_diagonalization_lie, neg_mulVec])), (hT.commutator_x _ _).trans (by rw [b, show _ *ᵥ v = v from m.2]; rfl)⟩
  have c_i_in_E := fun x => (matrix_mul_vec_eq_iff_commute (R := ℝ) p i x).1
  have k : ∀ x ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭), left_mult_conjugation D.L y *ᵥ x = x ∧ over_morphism_component_properties (t i) *ᵥ x = x ∧
      (linear_combination_ofR ℝ ρ x * linear_combination_ofR ℝ ρ y * over_morphism_component_properties (e i)).trace = q * (x ⬝ᵥ transpose_relation D.L ℝ *ᵥ y) := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, a, w, b, rfl⟩ := m
      refine ⟨(hθ.commutator_x _ _).trans (by rw [(predicates_coincide_on_domain hy).1 a.1, (predicates_coincide_on_domain hy).1 b.1, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg, neg_neg]),
        (hT.commutator_x _ _).trans (by rw [show _ *ᵥ v = v from a.2, show _ *ᵥ w = w from b.2]), ?_⟩
      have c := s y left_inverse_on_vector successor_x v a
      have witt_trunc_lift : ∀ X, (linear_combination_ofR ℝ ρ v * X * over_morphism_component_properties (e i)).trace = (X * linear_combination_ofR ℝ ρ v * over_morphism_component_properties (e i)).trace := fun X => by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (X * Y).trace) (c_i_in_E v a.2).symm
      have s2 : (linear_combination_ofR ℝ ρ (ad D.L ℝ v *ᵥ y) * linear_combination_ofR ℝ ρ w * over_morphism_component_properties (e i)).trace = (linear_combination_ofR ℝ ρ w * linear_combination_ofR ℝ ρ (ad D.L ℝ v *ᵥ y) * over_morphism_component_properties (e i)).trace := by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (linear_combination_ofR ℝ ρ w * Y).trace) (c_i_in_E _ c.2).symm
      have h1 := h _ (add_mem b c).1 (add_mem b c).2
      have h2 := h _ b.1 b.2
      have h3 := h _ c.1 c.2
      have h4 := congrArg (fun Y => (linear_combination_ofR ℝ ρ w * Y * over_morphism_component_properties (e i)).trace) (equivariant_bracket_commutator p v y)
      have := witt_trunc_lift (linear_combination_ofR ℝ ρ w * linear_combination_ofR ℝ ρ y)
      simp only [map_add, pow_two, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, dotProduct_add, s2, dot_product_symmetry _ w, mul_sub,
        sub_mul, trace_sub, ← mul_assoc] at h1 h2 h3 h4 this
      rw [ad_skew_orthogonality, equivariant_bracket_commutator p, sub_mul, sub_mul, trace_sub]
      linear_combination this - (h1 - h2 - h3) / 2 + h4
    | zero => simp
    | add x y _ _ u v => simp only [map_add, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, u, v, and_self]
    | smul c x _ u => simp only [map_smul, smul_mul_assoc, trace_smul, mulVec_smul, smul_dotProduct, u, mul_smul_comm, and_self]
  obtain ⟨y', m, o⟩ := proj (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy) (Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭)) y
  replace o : ∀ x ∈ _, (y - y') ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 := fun x m => neg_eq_zero.1 ((k x m).1 ▸ bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation _ x ▸ o x m)
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := k y' m
  have c : ∀ v ∈ 𝔭, over_morphism_component_properties (t i) *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0 := fun v a => ⟨a.2, by_contra fun n => by
    have b := s (y - y') (by rw [mulVec_sub, left_inverse_on_vector, matrix_right_inverse]) (by rw [mulVec_sub, successor_x, matrix_left_inverse]) v a
    have := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).dotProduct_mulVec_pos n
    rw [star_trivial, bilinear_form_equality ((predicates_coincide_on_domain hy).1 b.1), ad_skew_orthogonality, o _ (Submodule.subset_span ⟨_, a, _, b, rfl⟩), neg_zero] at this
    exact this.false⟩
  have idempotent_commutes_with_a := Commute.map (p.inv i).2.2.2.2.2.1.symm rat_matrix_to_real_matrix
  have exp_decay_factor : over_morphism_component_properties (e i) * over_morphism_component_properties (e i) = over_morphism_component_properties (e i) := (map_mul rat_matrix_to_real_matrix _ _).symm.trans (congrArg rat_matrix_to_real_matrix (p.inv i).2.2.2.1)
  obtain ⟨q_bracket_bound, e1⟩ := q_ne_zero_real (equivariant_bracket_commutator p) 2 exp_decay_factor c_i_in_E (fun x => commute_with_adjoin_element (equivariant_commutes_a p x) p.cm.2.2.2.2.2.1) (commute_with_adjoin_element idempotent_commutes_with_a p.cm.2.2.2.2.2.1) (by
    have : Commute (shifted_vector_descent_approximation_framework ρ z y) (over_morphism_component_properties (e i)) := (commute_with_z_from_a_and_rho p idempotent_commutes_with_a (c_i_in_E y successor_x).symm).symm
    exact (this.mul_pow 3).trans (by
      rw [IsIdempotentElem.pow_succ_eq 2 exp_decay_factor, pow_succ', mul_assoc, show shifted_vector_descent_approximation_framework ρ z y ^ 2 * _ = _ from (p.two i y hy (f i)).1, mul_neg]; rfl)) m successor_x matrix_left_inverse c
  obtain ⟨pm_identity, e2⟩ := q_ne_zero_real (r := ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) ad_antisymmetry_lie_algebra_adjoint_properties 1 (mul_one 1) (fun _ _ => .one_right _) (fun _ => .zero_right _) (.zero_right _)
    (by simpa [← ad_eq_linear_map] using (X_mem_domain_of_L hy).1) m successor_x matrix_left_inverse c
  rw [one_pow, one_mul, mul_one, ← ad_eq_linear_map, ← ad_eq_linear_map, ← ad_trace_bilinear_form] at e2
  refine ⟨q_bracket_bound / 4 / pm_identity, ?_⟩
  push_cast
  rw [← e1, unit_shift_lemma, e2, eq_div_iff fun n => c0 ?_]
  · ring
  have : y' = 0 := by_contra fun n' => by
    have := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).dotProduct_mulVec_pos n'
    rw [star_trivial, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, matrix_right_inverse, ← sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (o _ m)), dot_product_symmetry, e2, n, neg_zero] at this
    exact this.false
  have b := (c v₀ ⟨a0, index_three⟩).2
  rw [this, sub_zero] at b
  exact neg_eq_zero.1 ((ad_y_squared_neg_one hy a0).symm.trans (by rw [ad_antisymmetric_simultaneous_diagonalization_lie y v₀, b, neg_zero, mulVec_zero]))
variable (k : transcendence_setup_transcendence_approximation_main ρ ψ z y)
include k
theorem neg_2 (a0 : a ≠ 0) {P : sq_matrix m ℝ} {c : ℝ} (h : over_morphism_component_properties a * over_morphism_component_properties a * P = c • P) (n : P ≠ 0) : c < 0 := by
  obtain ⟨v, boolean_component_weight⟩ := not_forall.1 (mt ext_iff_mulVec.2 n)
  rw [zero_mulVec] at boolean_component_weight
  have k : (over_morphism_component_properties ψ * rotated_exponential ρ z y).PosDef := k
  have h1 := k.dotProduct_mulVec_pos (x := over_morphism_component_properties a *ᵥ P *ᵥ v) fun e => boolean_component_weight (mulVec_injective_of_isUnit
    ((pair_action_identity p.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) a0).map rat_matrix_to_real_matrix) (e.trans (mulVec_zero _).symm))
  rw [star_trivial, ← vecMul_transpose (over_morphism_component_properties a) (P *ᵥ v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ _ᵀ, ← mul_assoc, anti_schur_for_a p, neg_mul,
    mul_assoc, (commute_with_rotated_exponential p (.refl _) (commute_representation_with_a p y).symm).eq, neg_mulVec, ← mul_assoc, ← mulVec_mulVec _ _ (over_morphism_component_properties a), mulVec_mulVec _ (over_morphism_component_properties a),
    mulVec_mulVec v, h, smul_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, neg_pos] at h1
  exact neg_of_mul_neg_left h1 (k.dotProduct_mulVec_pos boolean_component_weight).le
theorem dual_annihilator_of_submodule (s : ∀ c : sq_matrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}) (y0_in_domain_X : D.y₀ ≠ 0) :
    ∃ B : Fin D.n → sq_matrix m ℚ, ∑ k, ρ k * B k = 1 := by
  let Φ : (Fin D.n → vec_2 m ℚ) →ₗ[ℚ] vec_2 m ℚ := ∑ k, (ρ k).mulVecLin ∘ₗ .proj k
  have hΦ : ∀ v, Φ v = ∑ k, ρ k *ᵥ v k := fun v => LinearMap.sum_apply _ _ _
  have h1 : ∀ i v, ρ i *ᵥ v ∈ LinearMap.range Φ := fun i v => ⟨Pi.single i v, by simp [hΦ, Pi.single_apply, apply_ite (mulVec _)]⟩
  rcases no_proper_invariant_submodule_commuting_element_lifts p k s (LinearMap.range Φ) (by
    rintro _ ⟨v, rfl⟩
    rw [hΦ, mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_mulVec, (p.lie i i).2.2, ← mulVec_mulVec]; exact h1 _ _) fun i v _ => h1 i v with h | h
  · have r : ∀ i, ρ i = 0 := fun i => ext_iff_mulVec.2 fun v => (h.le (h1 i v)).trans (zero_mulVec _).symm
    have f : ∀ u, integrality_conditions_main (t 0) u = u := fun u => (matrix_mul_vec_eq_iff_commute p 0 u).2 (by simp [linear_combination_ofR_apply, r, matrix_rat_cast_zero])
    obtain ⟨q, q0, h⟩ := p.prop
    refine (y0_in_domain_X (ad_trivial_kernel D.mem (ext_iff_mulVec.2 fun w => (zero_mulVec w).symm ▸ by_contra fun n => ?_))).elim
    have := h 0 _ galois_descent_framework.adjoint_action_invariant_subspace.y0_in_X_adjoint_action_invariant_subspace (f _) _ ⟨w, rfl⟩ (f _)
    exact (mul_pos q0 ((bounded_lattice_approximation.posDef_bounded_lattice_approximation galois_descent_framework.adjoint_action_invariant_subspace.y0_in_X_adjoint_action_invariant_subspace).dotProduct_mulVec_pos n)).ne' ((congrArg _ (bilinear_form_equality (ad_y_in_range D.mem w) _)).trans
      (this.symm.trans (by simp [r, over_morphism_component_properties])))
  choose v boolean_component_weight using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨fun k => of fun i j => v j k i, Matrix.ext fun i j => by
    simpa [hΦ, Matrix.sum_apply, one_apply, Pi.single_apply, mul_apply, mulVec, dotProduct] using congrFun (boolean_component_weight j) i⟩

end almost_complex_lattice_automorphic.descent_approximation_framework.affine_map_intertwining
