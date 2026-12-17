import Proofs.galois_bilinear_intertwining
import Proofs.local_global_transfer
import Proofs.weight_submodule_props

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A Complex
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2 multiplier_structure renaming_disjoint_prop)
variable {p : ℕ}

def twist_map (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem twist_map_injective (e : Loc p) : Function.Injective (twist_map e) := Subtype.val_injective.comp (inclusion_map_injective_pade_approximation_main e)
theorem embedding_frobenius_equivariance (e : Loc p) (w) : twist_map e (e.sigma_on_W w) = e.v.σ (twist_map e w) := e.hK.1 w.1
theorem embedding_image_in_valuation_ring (e : Loc p) (w) : twist_map e w ∈ e.w.V := (e.ι w).2
theorem relation_B_unique (k : local_field_conditions) {ι a b : Type} [Finite ι] [Finite a] [Finite b] (R : ι → Matrix a b ℂ → Prop) (u : ∀ i M M', R i M → R i M' → M = M')
    (s : ∀ i M (σ : fixed_weight_structure), R i M → R i (M.map σ)) : ∃ c, ∀ p (e : Loc p), c < p → ∀ i M, R i M → ∃ M₀ : Matrix a b e.W, M₀.map (twist_map e) = M := by
  have : ∀ t : ι × a × b, ∃ c, ∀ M, R t.1 M → ∀ p (e : Loc p), c < p → ∃ w, twist_map e w = M t.2.1 t.2.2 := fun t => by
    by_cases! h : ∃ M, R t.1 M
    · obtain ⟨M, h⟩ := h
      obtain ⟨q, f⟩ := scale_integer_matrix fun σ => congrFun₂ (u _ _ _ (s _ _ σ h) h) t.2.1 t.2.2
      exact (k.1 _ (f ▸ isAlgebraic_algebraMap q)).imp fun c g M' h' => u _ _ _ h h' ▸ g
    · exact ⟨0, fun M g => (h M g).elim⟩
  choose c h using this
  obtain ⟨c', g⟩ := Finite.exists_le c
  refine ⟨c', fun p e l i M r => ?_⟩
  choose w f using fun x y => h (i, x, y) M r p e ((g _).trans_lt l)
  exact ⟨of w, Matrix.ext f⟩
theorem commutes_with_ring_hom_valuation_embedding_lifting_2 {R R' : Type} [CommRing R] [CommRing R'] {l : ℕ} (φ : R →+* R') (u : Fin l → Rˣ) (w) :
    φ (prod_pow_units u w) = (prod_pow_units (fun k => Units.map (φ : R →* R') (u k)) w).1 := by
  change (Units.map (φ : R →* R') _).1 = _
  simp only [prod_pow_units, map_prod, map_zpow]
theorem fixed_by_ring_hom {R : Type} [CommRing R] {l : ℕ} {φ : R →+* R} {u : Fin l → Rˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (prod_pow_units u w) = prod_pow_units u w := by
  rw [commutes_with_ring_hom_valuation_embedding_lifting_2, show (fun k => Units.map (φ : R →* R) (u k)) = u from funext fun k => Units.ext (h k)]
theorem commutes_with_ring_hom_valuation_embedding_lifting_3 {R R' : Type} [CommRing R] [CommRing R'] {n l : ℕ} (H : graded_structure n l) (φ : R →+* R') (u : Fin l → Rˣ) :
    (diagonal_torus_element_root_group_frobenius H u).map φ = diagonal_torus_element_root_group_frobenius H fun k => Units.map φ (u k) := by simp only [diagonal_torus_element_root_group_frobenius, diagonal_map (map_zero φ), commutes_with_ring_hom_valuation_embedding_lifting_2]
theorem zeta_eval_pair (e : Loc p) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
theorem bounded_factorial_instance (w : loc_global_hypotheses) (e : Loc p) {c : ℂ} (m : c ∈ e.K) (z : c ≠ 0) (s : e.v.σ c = c) :
    ∃ (k : ℤ) (u : e.Wˣ), e.sigma_on_W u = u ∧ c = twist_map e u * p ^ (-k) := by
  have := (w.2 p e).1.1
  obtain ⟨-, pa, max_bound_bounded_arithmetic_instances_3_2, -⟩ := option_degree_weight w e
  have k : ∀ a : e.W, twist_map e a ≠ 0 → ∃ (j : ℕ) (u : e.Wˣ), twist_map e a = twist_map e u * p ^ j := fun a h => by
    obtain ⟨j, b, f, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := a) (x := p) (fun o => h (o ▸ map_zero _))
      fun o => max_bound_bounded_arithmetic_instances_3_2.ne_top (Ideal.span_singleton_eq_top.2 o)
    exact ⟨j, (is_unit_of_not_dvd_maximal pa max_bound_bounded_arithmetic_instances_3_2 f).unit, by simp [mul_comm]⟩
  obtain ⟨j, u, f⟩ : ∃ (k : ℤ) (u : e.Wˣ), c = twist_map e u * p ^ (-k) := (e.W.mem_or_inv_mem ⟨c, m⟩).elim
    (fun h => let ⟨j, u, f⟩ := k ⟨_, h⟩ z; ⟨-j, u, f.trans (by simp)⟩) fun h => by
      obtain ⟨j, u, f⟩ := k ⟨_, h⟩ (inv_ne_zero z)
      exact ⟨j, u⁻¹, inv_injective (f.trans (by simp [mul_comm]))⟩
  refine ⟨j, u, twist_map_injective e (mul_right_cancel₀ (zpow_ne_zero (-j) (zeta_eval_pair e)) ?_), f⟩
  rw [embedding_frobenius_equivariance, ← f, ← s, f, map_mul, map_zpow₀, map_natCast]
theorem smul_linear_map (e : Loc p) (u : e.Wˣ) (k : ℤ) : e.w.V.valuation (twist_map e u * p ^ k) = e.w.V.valuation p ^ k ∧ (twist_map e u * p ^ k ∈ e.w.V ↔ 0 ≤ k) := by
  have a : e.w.V.valuation (twist_map e u * p ^ k) = e.w.V.valuation p ^ k := by
    rw [map_mul, map_zpow₀, show e.w.V.valuation (twist_map e u) = 1 from (e.w.V.valuation_eq_one_iff _).1 (u.isUnit.map e.ι), one_mul]
  exact ⟨a, by rw [← e.w.V.valuation_le_one_iff, a, zpow_le_one_iff_right_of_lt_one₀ ((e.w.V.valuation.pos_iff).2 (zeta_eval_pair e)) e.w.lt]⟩
theorem rat_matrix_integer_lift (e : Loc p) {q : ℚ} {j : ℕ} (N : ℕ) (h : (((p ^ j : ℕ) : ℚ) * q).den = 1) (m : (p : ℂ) ^ N * q ∈ e.w.V) :
    (((p ^ N : ℕ) : ℚ) * q).den = 1 := by
  generalize f : ((p ^ N : ℕ) : ℚ) * q = r
  replace m : (r : ℂ) ∈ e.w.V := by simpa [← f] using m
  have p1 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)
  have d : r.den ∣ p ^ j := Int.natCast_dvd_natCast.1 (by
    convert Rat.den_dvd (p ^ N * (((p ^ j : ℕ) : ℚ) * q).num) (p ^ j : ℕ)
    rw [Rat.divInt_eq_div, Int.cast_mul, Rat.coe_int_num_of_den_eq_one h, ← f]
    push_cast
    field_simp)
  refine Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right _ (e.v.hp.1.coprime_iff_not_dvd.2 fun ⟨c, g⟩ => ?_).symm) d
  obtain ⟨a, b, t⟩ := r.isCoprime_num_den
  refine absurd ((smul_linear_map e 1 (-1)).2.1 ?_) (by norm_num)
  have t1 : (a * r.num + b * (p * c) : ℂ) = 1 := by rw [g] at t; exact_mod_cast t
  have t2 : (r * (p * c) : ℂ) = r.num := by have := r.mul_den_eq_num; rw [g] at this; exact_mod_cast this
  rw [Units.val_one, map_one, one_mul, _root_.zpow_neg_one, inv_eq_of_mul_eq_one_right (show (p : ℂ) * ((a * r + b) * c) = 1 by linear_combination t1 + a * t2)]
  exact mul_mem (add_mem (mul_mem (intCast_mem _ _) m) (intCast_mem _ _)) (natCast_mem _ _)

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {τ : sq_matrix D.n ℚ} {ν : Fin e.l₀ → ℤ} {u : Fin e.l₀ → e.Wˣ} {h : vec_2 D.n ℂ}
theorem matrix_mul_subring {T a b c : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {M' : Matrix b c ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i j, M' i j ∈ A) (i j) : (M * M') i j ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem matrix_vector_product_entries_in_subring {T a b : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {x : b → ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i, x i ∈ A) (i) : (M *ᵥ x) i ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _)
theorem k_implies_diagonal_condition {d} (k : multiplier_structure D D d τ) : lifting_condition_integrality_embedding_bounded D.L D.L (le_pow_base_bound τ) := bilinear_intertwine_iff_adjoint.2 (B.ad_intertwining_map (Rat.castHom ℂ) k.2.1.1)
variable (e) in
structure good_tuple_structure_polynomial_representation_and_determinant_solvers : Prop where
  w : loc_global_hypotheses
  d : main_structure_graded_algebra_evaluation_complex D e.𝔱 e.H₀ e.P₀
  P : ∃ P P' : sq_matrix D.n e.W, matrix_to_complex e P = e.P₀ ∧ matrix_to_complex e P' = e.P₀⁻¹
variable (e τ ν u) in
def cyclic_vector_property_cartan_subalgebra_spectral : Prop := (∀ k, e.sigma_on_W (u k) = u k) ∧
  le_pow_base_bound τ * e.P₀ = e.P₀ * diagonal fun j => twist_map e.toLoc (prod_pow_units u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))
theorem poly_size_bound {u : Fin e.l → e.Wˣ} (h : ∀ k, e.sigma_on_W (u k) = u k) : diagonal_torus_element_root_group_frobenius e.H u ∈ fixed_torus_set e :=
  ⟨differential_order.diagonal_in_full_torus u, (commutes_with_ring_hom_valuation_embedding_lifting_3 _ _ _).trans (congrArg _ (funext fun k => Units.ext (h k)))⟩
theorem cyclic_vector_property_cartan_subalgebra_spectral.fin {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {V ν' u' N} (w : joint_eigenvector e.H e.H₀ (matrix_to_complex e F * e.P₀) V) (i : IsUnit e.P₀) (g : cyclic_vector_property_cartan_subalgebra_spectral e τ ν u) (g' : cyclic_vector_property_cartan_subalgebra_spectral e e.δ ν' u') (m : V *ᵥ ν' = e.μ)
    (b : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ (N : ℕ)) :
    ∃ t ∈ fixed_torus_set e, (p : ℂ) ^ (2 * N) • (matrix_to_complex e F * le_pow_base_bound (τ * e.δ ^ N)) = matrix_to_complex e (t * diagonal_twist p e.H e.μ N (V *ᵥ ν) e.W * F) := by
  refine ⟨_, poly_size_bound (u := fun k => prod_pow_units (u * u' ^ N) (V k)) fun k => fixed_by_ring_hom (fun k => by simp [g.1, g'.1]) _, ?_⟩
  have k : le_pow_base_bound (e.δ ^ N) * e.P₀ = _ := (congrArg (· * _) (map_pow (Rat.castHom ℂ).mapMatrix _ _)).trans (SemiconjBy.pow_right g'.2.symm N).eq.symm
  rw [← Matrix.mul_one (_ • _), ← Matrix.mul_one (matrix_to_complex e (_ * F)), ← mul_nonsing_inv _ (is_unit_det_of_is_unit i), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [mul_integral_extension_automorphism_4, Matrix.smul_mul, Matrix.mul_assoc, mul_assoc, k, ← mul_assoc, g.2, mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_smul, transform_mul_action,
    Matrix.mul_assoc (matrix_to_complex e _) (matrix_to_complex e F), diagonal_pow, diagonal_mul_diagonal, ← diagonal_smul, diagonal_torus_element_root_group_frobenius, diagonal_twist, diagonal_mul_diagonal,
    show ∀ d, matrix_to_complex e (diagonal d) = diagonal fun i => twist_map e.toLoc (d i) from fun d => diagonal_map (map_zero (twist_map e.toLoc))]
  refine inner_product_identity.2 fun i j a => ?_
  have bound_iterated := abs_le.1 (b i)
  have k_leq_R_bound := abs_le.1 (dot_product_bounded_by_one e.toapprox_condition_A i)
  have cp : ∀ v, prod_pow_units (u' ^ N) v = prod_pow_units u' v ^ N := fun v => (Finset.prod_congr rfl fun k _ => by
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]).trans (Finset.prod_pow _ _ _)
  rw [unit_product_matrix_commute, ← w i j a, differential_order.prod_pow_units_mul, cp, map_mul, map_pow, map_natCast, ← zpow_natCast (p : ℂ) (Int.toNat _), Int.toNat_of_nonneg (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [Int.natCast_nonneg N])]
  simp only [Pi.smul_apply, Pi.pow_apply, w.dot_product a, m, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow,
    dotProduct_add, dotProduct_smul, sub_eq_add_neg, neg_add, zpow_add₀ (zeta_eval_pair e.toLoc), ← zpow_natCast (p : ℂ), ← zpow_natCast ((p : ℂ) ^ (_ : ℤ)),
    ← _root_.zpow_mul]
  push_cast
  rw [neg_mul, mul_comm _ (N : ℤ)]
  ring_nf
namespace good_tuple_structure_polynomial_representation_and_determinant_solvers
variable (s : good_tuple_structure_polynomial_representation_and_determinant_solvers e)
include s
theorem matrix_eq_entrywise {T : Type} [SetLike T ℂ] {A : T} (a : ∀ w, twist_map e.toLoc w ∈ A) : (∀ i j, e.P₀ i j ∈ A) ∧ ∀ i j, e.P₀⁻¹ i j ∈ A :=
  let ⟨_, _, b, c⟩ := s.P; ⟨fun _ _ => b ▸ a _, fun _ _ => c ▸ a _⟩
theorem reindexed_product_function : e.P₀.map e.v.σ = e.P₀ ∧ e.P₀⁻¹.map e.v.σ = e.P₀⁻¹ := by
  have a : e.P₀.map e.v.σ = e.P₀ := Matrix.ext e.fix.2.2
  exact ⟨a, (inv_eq_right_inv (by
    conv_lhs => lhs; rw [← a]
    rw [← Matrix.map_mul, s.d.r, Matrix.map_one _ (map_zero _) (map_one _)])).symm⟩
theorem digit_weighted_with_piecewise_gamma {d} (k : multiplier_structure D D d τ) (f : ∀ a ∈ e.𝔱, τ *ᵥ a = a) : ∃ ν u, cyclic_vector_property_cartan_subalgebra_spectral e τ ν u := by
  obtain ⟨v, a⟩ := s.d.tor (k_implies_diagonal_condition k) (unit_mul_inv_eq_one_sieve_and_relation_foundation k) fun x m => M.span_le_iff (W := LinearMap.eqLocus (le_pow_base_bound τ).mulVecLin LinearMap.id) (fun t b =>
    funext fun i => ((Rat.castHom ℂ).map_mulVec τ t i).symm.trans (congrArg _ (congrFun (f t b) i))) m
  have b : diagonal_torus_element_root_group_frobenius e.H₀ v = e.P₀⁻¹ * (le_pow_base_bound τ * e.P₀) := by rw [a, ← mul_assoc, s.d.p_lifts_to_ring, one_mul]
  have c := s.matrix_eq_entrywise (A := e.K) fun w => w.1.2
  choose ν u f g using fun k => (s.d.σ.base.1 k).elim fun i o => by
    have t : (v k : ℂ) = diagonal_torus_element_root_group_frobenius e.H₀ v i i := by rw [diagonal_torus_element_root_group_frobenius, diagonal_apply_eq, o, differential_order.prod_pow_units_single]
    exact bounded_factorial_instance s.w e.toLoc (c := v k) (t ▸ b ▸ matrix_mul_subring c.2 (matrix_mul_subring (fun i j => SubfieldClass.ratCast_mem _ _) c.1) i i) (v k).ne_zero (by
      rw [t, ← map_apply (f := e.v.σ), b, Matrix.map_mul, Matrix.map_mul, s.reindexed_product_function.1, s.reindexed_product_function.2,
        show (le_pow_base_bound τ).map e.v.σ = le_pow_base_bound τ from Matrix.ext fun i j => map_ratCast e.v.σ (τ i j)])
  refine ⟨ν, u, f, a.trans (congrArg _ (congrArg diagonal (funext fun j => ?_)))⟩
  rw [show v = (fun k => Units.map (twist_map e.toLoc) (u k)) * fun k => Units.mk0 _ (zeta_eval_pair e.toLoc) ^ (-ν) k from
    funext fun k => Units.ext (by simpa using g k), differential_order.prod_pow_units_mul, differential_order.prod_pow_const_eq_dot, commutes_with_ring_hom_valuation_embedding_lifting_2]
  simp
variable (g : cyclic_vector_property_cartan_subalgebra_spectral e τ ν u)
include g
theorem int (N : ℕ) : (∀ i j, (p : ℂ) ^ N * τ i j ∈ e.w.V) ↔ ∀ j, e.H₀.wt j ⬝ᵥ ν ≤ N := by
  have c := s.matrix_eq_entrywise (embedding_image_in_valuation_ring e.toLoc)
  have k := congrArg ((p : ℂ) ^ N • ·) g.2
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at k
  have v : ∀ j, ((p : ℂ) ^ N • fun j => twist_map e.toLoc (prod_pow_units u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) j ∈ e.w.V ↔ e.H₀.wt j ⬝ᵥ ν ≤ N :=
    fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← zpow_natCast, ← zpow_add₀ (zeta_eval_pair e.toLoc), (smul_linear_map _ _ _).2, ← sub_eq_add_neg, sub_nonneg]
  simp only [← v]
  generalize ((p : ℂ) ^ N • fun j => twist_map e.toLoc (prod_pow_units u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) = d at k
  refine ⟨fun a j => ?_, fun a => show ∀ i j, ((p : ℂ) ^ N • le_pow_base_bound τ) i j ∈ e.w.V from ?_⟩
  · rw [← diagonal_apply_eq d, ← one_mul (diagonal d), ← s.d.p_lifts_to_ring, mul_assoc, ← k]
    exact matrix_mul_subring c.2 (matrix_mul_subring (M := (p : ℂ) ^ N • le_pow_base_bound τ) a c.1) j j
  · rw [← mul_one (_ • _), ← s.d.r, ← mul_assoc, k]
    exact matrix_mul_subring (matrix_mul_subring c.1 fun i j => by rw [diagonal_apply]; split_ifs; exacts [a i, zero_mem _]) c.2
theorem action_preserves_membership {d} (k : multiplier_structure D D d τ) : cyclic_vector_property_cartan_subalgebra_spectral e τ⁻¹ (-ν) u⁻¹ := by
  refine ⟨fun j => congrArg (fun x : e.Wˣ => x⁻¹.1) (Units.ext (g.1 j) : Units.map (e.sigma_on_W : e.W →* e.W) (u j) = u j), ?_⟩
  rw [← one_mul (_ * diagonal _), ← norm_of_unit_mul_inv_eq_one k, mul_assoc, ← mul_assoc (le_pow_base_bound τ), g.2, mul_assoc, diagonal_mul_diagonal]
  refine congrArg _ ((mul_one _).symm.trans (congrArg _ (diagonal_one.symm.trans (congrArg _ (funext fun j => ?_)))))
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← differential_order.prod_pow_units_mul, mul_inv_cancel, ← zpow_add₀ (zeta_eval_pair e.toLoc)]
  simp [prod_pow_units]
theorem extract_witness_from_existential_bounded_field_degree_framework {N : ℕ} (k : multiplier_structure D D (p ^ N) τ) (j) : |e.H₀.wt j ⬝ᵥ ν| ≤ N := by
  have a := (s.int g N).1 fun i j => by
    obtain ⟨A, f⟩ := (iff_integral_extension_automorphism.1 k).2.2.2.2.1
    rw [show (p : ℂ) ^ N * τ i j = A i j by exact_mod_cast (congrFun₂ f i j).symm]
    exact intCast_mem _ _
  obtain ⟨i, f⟩ := differential_order.weight_inverse_exists s.d.σ j
  exact abs_le'.2 ⟨a j, differential_order.weight_dot_product_negation f ν ▸ a i⟩
theorem mul_preservation {N j : ℕ} (k : multiplier_structure D D (p ^ j) τ) (b : ∀ j, |e.H₀.wt j ⬝ᵥ ν| ≤ N) : multiplier_structure D D (p ^ N) τ :=
  let ⟨_, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := iff_integral_extension_automorphism.1 k
  iff_integral_extension_automorphism.2 ⟨pow_pos e.v.hp.1.pos _, a1, a2, a3, den_one_iff_int_mul.1 fun i j => rat_matrix_integer_lift e.toLoc N (den_one_iff_int_mul.2 a_le_t_minus_invR_times_J_with_Q i j) ((s.int g N).2 (fun j => (abs_le'.1 (b j)).1) i j),
    den_one_iff_int_mul.1 fun i j => rat_matrix_integer_lift e.toLoc N (den_one_iff_int_mul.2 ackermann_bound_by_A i j) ((s.int (s.action_preserves_membership g k) N).2 (fun j => dotProduct_neg _ ν ▸ (abs_le'.1 (b j)).2) i j)⟩
variable (t : matrix_degree_bounded.toroidal_decomposition_data e.w e.𝔱 3 h τ) (m : h ∈ cons_bit e.𝔱)
include t m
theorem val {j} {k : ℤ} (a : property_z_monotone_in_R e.H₀ j (e.P₀⁻¹ *ᵥ h) = k) : e.H₀.wt j ⬝ᵥ ν = -k := by
  have := t.2.2.2 (e.P₀ *ᵥ prime_bound j) k _ (fun z => weight_vector_nonzero_valuation_embedding_lifting (by rw [← s.d.tower_10_pow_100 (prime_bound _), z, mulVec_zero]))
    (by rw [← s.d.int_to_real_add_hom h, ← b_eq_ad_mul_vec, ← s.d.homogenize_with_none, bilinear_on_weight_vector (s.d.action_preserves_C m), mulVec_smul, a]) (by rw [mulVec_mulVec, g.2, ← mulVec_mulVec, differential_order.diagonal_mul_single_eq_smul, mulVec_smul])
  rw [(smul_linear_map _ _ _).1] at this
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ ((e.w.V.valuation.pos_iff).2 (zeta_eval_pair e.toLoc)) e.w.lt.ne this)
theorem identity_lift_in_equivalence_class (z : ∀ x, (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) : renaming_disjoint_prop e.w D τ := fun x a => by
  have c := s.matrix_eq_entrywise (embedding_image_in_valuation_ring e.toLoc)
  have k : ∀ x, (∀ i, (e.P₀ *ᵥ x) i ∈ e.w.V) ↔ ∀ i, x i ∈ e.w.V := fun x => ⟨fun b => s.d.tower_10_pow_100 x ▸ matrix_vector_product_entries_in_subring c.2 b, matrix_vector_product_entries_in_subring c.1⟩
  have o := congrArg (e.P₀⁻¹ *ᵥ ·) (z x a)
  simp only [← b_eq_ad_mul_vec, s.d.homogenize_with_none.action_preserves_membership s.d.r _ _, mulVec_zero] at o
  rw [← s.d.int_to_real_add_hom x, mulVec_mulVec _ (le_pow_base_bound τ), g.2, ← mulVec_mulVec _ e.P₀, k, k]
  refine forall_congr' fun j => ?_
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 ((bilinear_on_kernel (s.d.action_preserves_C m) _ j).symm.trans (congrFun o j)) with b | b
  · rw [s.val g t m (k := 0) (b.trans Int.cast_zero.symm), neg_neg, zpow_zero, mul_one]
    exact ⟨mul_mem (embedding_image_in_valuation_ring _ _), fun f => by
      have := mul_mem (embedding_image_in_valuation_ring _ (prod_pow_units u (e.H₀.wt j))⁻¹.1) f
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this⟩
  · rw [b, mul_zero]
end good_tuple_structure_polynomial_representation_and_determinant_solvers
theorem left_inverse_uniqueness {n N} {L : structure_alt_jac n} (k : (transpose_relation L ℂ).det ≠ 0) {Q : Matrix (Fin N) (Fin n) ℂ} {S S' : Matrix (Fin n) (Fin N) ℂ} (a : Q * S = 1)
    (a' : Q * S' = 1) (c : local_chart_structure_nonvanishing_interpolation L (S * Q)) (c' : local_chart_structure_nonvanishing_interpolation L (S' * Q)) : S = S' := by
  have := local_chart_structure_nonvanishing_interpolation.integrable_zero_2 k (fun y => (c y).sub_left (c' y)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, a, a', Matrix.one_mul, sub_self])
  rw [← Matrix.mul_one S, ← a', ← Matrix.mul_assoc, sub_eq_zero.1 this, Matrix.mul_assoc, a', Matrix.mul_one]
theorem matrix_map_injective {a b : Type} : Function.Injective (matrix_to_complex e (a := a) (b := b)) := Matrix.map_injective (twist_map_injective e.toLoc)
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.filter_mul_step (s : good_tuple_structure_polynomial_representation_and_determinant_solvers e) {E V} (f : period_domain_seminorm_axiom_bundle e.toapprox_condition_A D.y₀ E) (q : intertwining_matrix_structure_valuation_embedding_lifting e.H e.H₀ (E * e.P₀)) (w : joint_eigenvector e.H e.H₀ (E * e.P₀) V) :
    (multiplier_structure D D p e.δ ∧ renaming_disjoint_prop e.w D e.δ) ∧ ∃ ν u, cyclic_vector_property_cartan_subalgebra_spectral e e.δ ν u ∧ V *ᵥ ν = e.μ := by
  have t := e.M_of.opaque_composition_claim
  obtain ⟨j, k⟩ := t.1
  obtain ⟨ν, u, g⟩ := s.digit_weighted_with_piecewise_gamma k t.2.1
  have m := s.d.y0_in_domain_X I
  refine ⟨⟨(congrArg (multiplier_structure D D · e.δ) (pow_one p)).mp (s.mul_preservation g k fun j => ?_), s.identity_lift_in_equivalence_class g t m fun x a => ?_⟩, ν, u, g, weight_dot_product_injective e.hH.1 fun i => ?_⟩
  · obtain ⟨z, a, b⟩ := LT.span_covers_top D.mem (x := e.P₀ *ᵥ prime_bound j) (fun z => weight_vector_nonzero_valuation_embedding_lifting (by rw [← s.d.tower_10_pow_100 (prime_bound _), z, mulVec_zero])) (by
      rw [← s.d.int_to_real_add_hom (unit_conjugate _), ← b_eq_ad_mul_vec, ← s.d.homogenize_with_none, bilinear_on_weight_vector (s.d.action_preserves_C (M.maps_into e.tower_one_lower_bound.1.2.2)), mulVec_smul])
    rwa [s.val g t m (k := -z) (by rw [mulVec_smul, map_smul, b, smul_eq_mul, ← mul_assoc]; simp), neg_neg]
  · rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]
    exact (congrArg _ (a _ e.tower_one_lower_bound.1.1)).trans (smul_zero _)
  · obtain ⟨j, a⟩ := q.row i
    rw [← w.dot_product a, s.val g t m (k := -(e.H.wt i ⬝ᵥ e.μ)) (by
      rw [q.matrix_eq_entrywise (s.d.action_preserves_C m) a, ← mulVec_mulVec, s.d.int_to_real_add_hom, Int.cast_neg, ← (f.co (s.d.e_mul_vx_in_eigenspace q (s.d.y0_in_domain_X _))).2, neg_smul, mulVec_neg, map_neg, neg_neg]), neg_neg]

theorem etale_and_subring (w : loc_global_hypotheses) (k : local_field_conditions) (ap : heat_kernel_expansion) : existence_of_special_element_F := fun D C g ite_choice => by
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.is_lift_unique a'.1 hb a.2 a'.2
  have double_submodule_via_product : ∀ (t : Fin g.l → _) Q (σ : fixed_weight_structure), (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, h₁⟩ := relation_B_unique k _ u1 double_submodule_via_product
  obtain ⟨c₂, h₂⟩ := relation_B_unique k (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (intertwining_matrix_structure_valuation_embedding_lifting g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ local_chart_structure_nonvanishing_interpolation g.H₀.L (S * Q))
    (fun t S S' ⟨Q, a, c, d⟩ ⟨Q', a', c', d'⟩ => by obtain rfl := u1 t Q Q' a a'; exact left_inverse_uniqueness (determinant_nat_abs a.1.σ₀) c c' d d')
    fun t S σ ⟨Q, a, c, d⟩ => ⟨_, double_submodule_via_product t Q σ a, by rw [← Matrix.map_mul, c, Matrix.map_one _ (map_zero _) (map_one _)],
      by rw [← Matrix.map_mul]; exact d.map σ⟩
  obtain ⟨c₃, -, h₃⟩ := ap D C g ite_choice
  refine ⟨c₁ + c₂ + c₃ + 1, by omega, fun p _ e u l => ?_⟩
  have s : good_tuple_structure_polynomial_representation_and_determinant_solvers e := ⟨w, all_data_admit_good_polynomial_valuation_embedding_lifting_3 D C e.tolocal_data_structure_weight_decomposition_proximity, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.M_of.gamma_component_divisibility
  obtain ⟨a, ha, x, E, on⟩ := e.full_system_cond.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.product_sum_eval diagonalization_by_weight_action_algebraic_group_decomposition_2 ((frame_iff_frame_at_point (s := e.toapprox_condition_A)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.main_result
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : matrix_to_complex e (Q * P') = g * E := by rw [transform_mul_action, p2, show matrix_to_complex e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (double_submodule_via_product t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := differential_order.G_has_inverses (H_satisfies_conditions e.hH.1).1.tohypothesis_structure_nonzero_weights g1
  have hE : E = g' * matrix_to_complex e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 double_submodule_via_product
  generalize Q * P' = F at *
  obtain ⟨V, index_map_apply⟩ := q.index_map_apply
  obtain ⟨dl, ν', u', height_bound_transfer_abstract, mu⟩ := s.filter_mul_step f q index_map_apply
  refine ⟨⟨frame_iff_frame_at_point.2 f, matrix_map_injective ?_, fun a m => s.d.e_mul_vx_in_eigenspace q (M.maps_into (coe_mem_real_span m))⟩, ⟨P * S, matrix_map_injective ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν extract_witness_from_existential_bounded_field_degree_framework => ?_⟩
  · rw [Matrix.map_mul, s.reindexed_product_function.1] at sF
    rw [← Matrix.mul_one (matrix_to_complex e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => embedding_frobenius_equivariance _ _
  · rw [transform_mul_action, transform_mul_action, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (twist_map e.toLoc)) (map_one (twist_map e.toLoc))).symm
  · have c := cd.matrix_conjugate s.d.homogenize_with_none s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [transform_mul_action, transform_mul_action, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (twist_map e.toLoc) * matrix_to_complex e F)
    generalize e.P₀ * S.map (twist_map e.toLoc) = T at *
    have k : ∀ d β, multiplier_structure D D d β → T * matrix_to_complex e F * le_pow_base_bound β * (T * matrix_to_complex e F) = T * matrix_to_complex e F * le_pow_base_bound β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (annihilator_preserved_under_exponential hk ((f.ker ((T * matrix_to_complex e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have matrix_right_inverse := k _ _ (norm_one_is_unit one_pos)
    have matrix_left_inverse := k _ _ hk
    have unit_shift_lemma := k _ _ (inv_integral_extension_automorphism hk)
    rw [one_integral_extension_automorphism, mul_one] at matrix_right_inverse
    generalize T * matrix_to_complex e F = π at *
    have := local_chart_structure_nonvanishing_interpolation.integrable_zero_2 (M_nonsingular D.mem) (fun y => (c.matrix_conjugate (k_implies_diagonal_condition hk) (unit_mul_inv_eq_one_sieve_and_relation_foundation hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) le_pow_base_bound α * π * norm_of_unit_mul_inv_eq_one hk * π * le_pow_base_bound α⁻¹ + le_pow_base_bound α * matrix_right_inverse * le_pow_base_bound α⁻¹ - le_pow_base_bound α * unit_shift_lemma - matrix_left_inverse * le_pow_base_bound α⁻¹ - π * unit_mul_inv_eq_one_sieve_and_relation_foundation hk + matrix_right_inverse)
    change le_pow_base_bound α * π = π * le_pow_base_bound α
    linear_combination (norm := noncomm_ring) this * le_pow_base_bound α - le_pow_base_bound α * π * norm_of_unit_mul_inv_eq_one hk
  · obtain ⟨g₂, double_poly_map, rfl⟩ := e.full_system_cond.property_downward _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem double_poly_map g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.digit_weighted_with_piecewise_gamma hk t.2.1
    have extract_witness_from_existential_bounded_field_degree_framework : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; index_map_apply.dot_product a ν ▸ s.extract_witness_from_existential_bounded_field_degree_framework dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin index_map_apply s.d.un height_bound_transfer_abstract mu extract_witness_from_existential_bounded_field_degree_framework
    exact ⟨s.identity_lift_in_equivalence_class dg t (M.span_equals ▸ m) z, _, t', t1, extract_witness_from_existential_bounded_field_degree_framework, t2⟩
  · obtain ⟨w_measure, rfl, z, y, co, z'⟩ := q.lift index_map_apply ν
    have m := (s.d.eval_shift_hom _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.M_of.zero_t _ (M.span_equals ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.int_to_real_add_hom x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← b_eq_ad_mul_vec, s.d.homogenize_with_none.action_preserves_membership s.d.r _ _, s.d.tower_10_pow_100, bilinear_on_kernel (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.digit_weighted_with_piecewise_gamma hk t.2.1
    obtain rfl : ν = w_measure := weight_dot_product_injective s.d.σ fun j => (s.val dg t m (by rw [s.d.tower_10_pow_100, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin index_map_apply s.d.un height_bound_transfer_abstract mu extract_witness_from_existential_bounded_field_degree_framework
    refine ⟨τ, t', t1, ⟨_, t, s.mul_preservation dg hk fun j => ?_, M.span_equals ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (matrix_to_complex e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => index_map_apply.dot_product a ν ▸ extract_witness_from_existential_bounded_field_degree_framework i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.int_to_real_add_hom x, ← b_eq_ad_mul_vec, ← s.d.homogenize_with_none, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.int_to_real_add_hom, (f.ker x).2 a]), neg_zero, mulVec_zero]

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
