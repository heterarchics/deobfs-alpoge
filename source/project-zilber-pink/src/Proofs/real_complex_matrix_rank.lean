import Proofs.representation_lift_maps
import Proofs.matrix_commutator_hom
import Proofs.matrix_analytic_spectral
import Proofs.matrix_exp_rank_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.spectral_analytic_decomposition
open Matrix Polynomial matroid_structure_entropy_decomposition_determinant_4 matrix_determinant_diophantine_approximation.A Topology
open W (integrality_conditions_main over_morphism_component_properties height_growth_structure Pair)
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z A B : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {g h : sq_matrix D.n ℝ} {x y : vec_2 D.n ℝ}
def cast_to_complex : sq_matrix m ℝ →ₐ[ℝ] sq_matrix m ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
theorem complex_lift_injective : Function.Injective (cast_to_complex (m := m)) := Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
theorem rational_matrix_fixed_by_ring_endomorphism (σ : ℂ →+* ℂ) (c : sq_matrix m ℚ) : (cast_to_complex (over_morphism_component_properties c)).map σ = cast_to_complex (over_morphism_component_properties c) := Matrix.ext fun i j => map_ratCast σ (c i j)
theorem complex_matrix_map_commutes_with_star (v : vec_2 m ℂ) : cast_to_complex A *ᵥ star v = star (cast_to_complex A *ᵥ v) := funext fun i => by simp [cast_to_complex, mulVec, dotProduct]
theorem real_matrix_map_commutes_with_coe (v : vec_2 m ℝ) : cast_to_complex A *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := funext fun i => by simp [cast_to_complex, mulVec, dotProduct]
theorem rank_preserved_under_complexification (c : sq_matrix m ℚ) : (cast_to_complex (over_morphism_component_properties c)).rank = c.rank ∧ (over_morphism_component_properties c).rank = c.rank :=
  ⟨LT.M.rank_preserved_under_field_map (algebraMap ℚ ℂ) c, LT.M.rank_preserved_under_field_map (algebraMap ℚ ℝ) c⟩
theorem rank_in_subset {U : sq_matrix m ℝ} (u : IsUnit U) (h : A * U = U * B) : A.rank = B.rank := by
  rw [← rank_mul_eq_left_of_isUnit_det U A ((isUnit_iff_isUnit_det U).1 u), h,
    rank_mul_eq_right_of_isUnit_det U B ((isUnit_iff_isUnit_det U).1 u)]
theorem mk {s : Finset ℂ} {P : ℂ → sq_matrix m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, good_pair_structure_good_pair_approximation (cast_to_complex A) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0)
    {ε : ℂ → ℂ} (h : ∀ l ∈ s, ε l * ε l = -1) : ∃ u, (u ∈ Algebra.adjoin ℝ {A} ∧ u ^ 2 = -1) ∧
      ∀ l ∈ s, 0 < l.im → ∀ v, cast_to_complex A *ᵥ v = l • v → cast_to_complex u *ᵥ v = ε l • v := by
  obtain ⟨Q, k⟩ := rel (s := s) (ε := fun l => if 0 < l.im then ε l else starRingEnd ℂ (ε (starRingEnd ℂ l))) fun l a =>
    ⟨(hs l a).2.1, by rcases (hs l a).2.2.lt_or_gt with b | b <;> simp [b, b.not_gt]⟩
  have c : cast_to_complex (aeval A Q) = aeval (cast_to_complex A) (Q.map (algebraMap ℝ ℂ)) := by rw [aeval_map_algebraMap, aeval_algHom_apply]
  refine ⟨_, ⟨aeval_mem_adjoin_singleton ℝ A (p := Q), complex_lift_injective ?_⟩, fun l a b v w => by rw [c, eval2_hom_fst_eq_aeval w, k l a]; simp [b]⟩
  rw [map_pow, map_neg, map_one, c, ← map_pow, ← mul_one (aeval _ _), ← s1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [ev (hs l a).1.1, eval_pow, k l a, ← neg_one_smul ℂ, sq]
  congr 1
  split_ifs
  exacts [h l a, by rw [← map_mul, h _ (hs l a).2.1, map_neg, map_one]]
variable (ρ) in
def real_cast_bound_at_level : vec_2 D.n ℝ →ₗ[ℝ] sq_matrix m ℂ := cast_to_complex.toLinearMap ∘ₗ continuous_linear_map_pi_proj ρ
variable (ρ z y) in
def is_symplectic_form : Set (sq_matrix m ℂ) := {T ∈ Set.range (real_cast_bound_at_level ρ) | Commute (cast_to_complex (shifted_vector_descent_approximation_framework ρ z y)) T}
variable (p : Pair D m ρ ψ a z t e)
include p
theorem idempotent_commutes_with_a (i) : Commute (over_morphism_component_properties (e i)) (over_morphism_component_properties a) := Commute.map (p.inv i).2.2.2.2.2.1.symm rat_matrix_to_real_matrix
theorem pair_well_formed (u : Lift ρ ψ a g A) : IsUnit A := .of_mul_eq_one _ (lift_inv_x p u).2.1
theorem val_adjugate (u : Lift ρ ψ a g A) {i} (h : B * A = A * over_morphism_component_properties (e i)) : Bᵀ * over_morphism_component_properties ψ = over_morphism_component_properties ψ * B := by
  refine (pair_well_formed p u).mul_right_cancel (((isUnit_transpose A).2 (pair_well_formed p u)).mul_left_cancel ?_)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, u.1, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, u.1]
  simpa only [map_mul, matrix_rat_to_real_transpose_commutes, rational_to_real_embedding_preserves] using congrArg rat_matrix_to_real_matrix (p.inv i).2.2.2.2.1
theorem of_lb_and (i) (v : vec_2 D.n ℝ) : Commute (linear_map_from_basis ρ (over_morphism_component_properties (1 + t i) *ᵥ v)) (over_morphism_component_properties (e i)) := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (over_morphism_component_properties (e i)) ∘ₗ continuous_linear_map_pi_proj ρ)
    (LinearMap.mulLeft ℝ (over_morphism_component_properties (e i)) ∘ₗ continuous_linear_map_pi_proj ρ))).2 (Set.forall_mem_range.2 fun k => ?_) ((range_mulVecLin (over_morphism_component_properties (1 + t i))).le ⟨v, rfl⟩)
  have := Commute.map (((p.inv i).2.2.2.2.2.2 ((1 + t i).col k)).1 (funext fun j => congrFun₂
    (by rw [mul_add, mul_one, (p.inv i).2.1, add_comm] : t i * (1 + t i) = 1 + t i) j k)) rat_matrix_to_real_matrix
  rwa [← rational_to_real_embedding_preserves, representation_map_on_linear_combination] at this
theorem c_vertex_element (hy : y ∈ D.X) (trace_sequence : ∀ v ∈ D.pp y, (∀ i, integrality_conditions_main (t i) v = -v) → v = 0) (x : vec_2 D.n ℝ) : ∃ (w : Fin 2 → _) (k : _),
    x = w 0 + w 1 + k ∧ (∀ i, Commute (linear_map_from_basis ρ (w i)) (over_morphism_component_properties (e i))) ∧ Commute (linear_map_from_basis ρ k) (shifted_vector_descent_approximation_framework ρ z y) := by
  have top : LinearMap.range (over_morphism_component_properties (1 + t 0)).mulVecLin ⊔ LinearMap.range (over_morphism_component_properties (1 + t 1)).mulVecLin ⊔
      LinearMap.range (1 + ad D.L ℝ y ^ 2).mulVecLin = ⊤ := by
    by_contra n
    obtain ⟨φ, f_i_nonzero, f⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have d := L.M_nonsingular (R := ℝ) (L.X_mem_domain_of_L hy)
    obtain ⟨v, boolean_component_weight⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) fun i => φ (Pi.single i 1)
    have integrated_slice_measure : ∀ x, φ x = x ⬝ᵥ transpose_relation D.L ℝ *ᵥ v := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [boolean_component_weight, dotProduct]
    have k : ∀ M : sq_matrix D.n ℝ, (∀ x, (M *ᵥ x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ v = x ⬝ᵥ transpose_relation D.L ℝ *ᵥ M *ᵥ v) → (∀ x, φ ((1 + M) *ᵥ x) = 0) →
        M *ᵥ v = -v := fun M s h => eq_neg_of_add_eq_zero_right (eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero _ fun x => by
      rw [dotProduct_comm, mulVec_add, dotProduct_add, ← s, ← add_dotProduct, ← integrated_slice_measure, ← h x, add_mulVec, one_mulVec]))
    simp only [sup_le_iff] at f
    refine f_i_nonzero (LinearMap.ext fun x => ?_)
    rw [integrated_slice_measure, trace_sequence v ⟨-(ad D.L ℝ y *ᵥ v), ?_⟩ fun i => k (over_morphism_component_properties (t i)) (fun x => ?_) fun x => ?_]
    · simp
    · rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, ← sq, k _ (fun x => by
        rw [sq, ← mulVec_mulVec, L.ad_skew_orthogonality, L.ad_skew_orthogonality, neg_neg, mulVec_mulVec v]) fun x => f.2 ⟨x, rfl⟩, neg_neg]
    · have s : over_morphism_component_properties (t i) * over_morphism_component_properties (t i) = 1 := by rw [rational_to_real_embedding_preserves, ← map_mul, (p.inv i).2.1, map_one]
      have c : ∀ x, ad D.L ℝ (over_morphism_component_properties (t i) *ᵥ x) = over_morphism_component_properties (t i) * ad D.L ℝ x * over_morphism_component_properties (t i) := fun x => by
        rw [show over_morphism_component_properties (t i) * ad D.L ℝ x = ad D.L ℝ (over_morphism_component_properties (t i) *ᵥ x) * over_morphism_component_properties (t i) from L.hom_equivariance_of_ad (p.inv i).1.2.2 x, mul_assoc, s, mul_one]
      rw [L.ad_trace_bilinear_form, L.ad_trace_bilinear_form, c, c, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
    · rw [rational_to_real_embedding_preserves, ← map_one rat_matrix_to_real_matrix, ← map_add]
      fin_cases i
      exacts [f.1.1 ⟨x, rfl⟩, f.1.2 ⟨x, rfl⟩]
  obtain ⟨_, h, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨![_, _], _, rfl, Fin.forall_fin_two.2 ⟨of_lb_and p 0 u, of_lb_and p 1 v⟩, commute_with_z_from_a_and_rho p (commute_representation_with_a p _) (sub_eq_zero.1 ((representation_preserves_commutator_commuting_element_lifts p y _).symm.trans ?_)).symm⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_add, mul_one, ← pow_succ', (L.X_mem_domain_of_L hy).1, add_neg_cancel, zero_mulVec, rho_linear_map_apply, map_zero]
theorem no_eigenvalue_for_nonzero_scalar (k : transcendence_setup_transcendence_approximation_main ρ ψ z y) {c : ℝ} (c0 : c ≠ 0) {v : vec_2 m ℝ} (h : over_morphism_component_properties a *ᵥ v = c • v) : v = 0 := by_contra fun n => by
  have := k.dotProduct_mulVec_pos n
  have s : (over_morphism_component_properties a *ᵥ v) ⬝ᵥ (over_morphism_component_properties ψ * rotated_exponential ρ z y) *ᵥ v = -(v ⬝ᵥ (over_morphism_component_properties ψ * rotated_exponential ρ z y) *ᵥ over_morphism_component_properties a *ᵥ v) := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, anti_schur_for_a p, neg_mul, mul_assoc,
      (commute_with_rotated_exponential p (.refl _) (commute_representation_with_a p y).symm).eq, mul_assoc, neg_mulVec, dotProduct_neg]
  rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, self_eq_neg, mul_eq_zero] at s
  exact this.ne' (s.resolve_left c0)
theorem lift_matrix_invariance (hy : y ∈ D.X) (u : g ∈ height_growth_structure D) (v : g *ᵥ y = y) : ∃ B, Lift ρ ψ a g B ∧ cast_to_complex B ∈ Submonoid.closure (exp '' is_symplectic_form ρ z y) := by
  refine connected_group_induction (P := fun g => ∃ B, Lift ρ ψ a g B ∧ cast_to_complex B ∈ Submonoid.closure (exp '' is_symplectic_form ρ z y)) ((beta_characterization_via_ring_hom D).2.2.2.2 y hy).2.1
    (Set.sep_subset _ _) ⟨one_mem_central_idempotent_decomposition, one_mulVec _⟩ (((continuous_linear_map_pi_proj ρ).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
    (unit_avoidance_subset (shifted_vector_descent_approximation_framework ρ z y))) (fun g a x o b => ?_) ⟨1, lift_one_eq_one, by rw [map_one]; exact one_mem _⟩ g ⟨u, v⟩
  have c : Commute (shifted_vector_descent_approximation_framework ρ z y) (linear_map_from_basis ρ x) := o (by
    have := lift_intertwines_action p (lift_of_exponential p x) y
    rw [show exp (ad D.L ℝ x) *ᵥ y = y by simpa only [← mulVec_mulVec, a.2] using b.2] at this; exact this.symm)
  have k : ∀ x, Commute (shifted_vector_descent_approximation_framework ρ z y) (linear_map_from_basis ρ x) → cast_to_complex (exp (linear_map_from_basis ρ x)) ∈ Submonoid.closure (exp '' is_symplectic_form ρ z y) := fun x c => by
    open scoped Matrix.Norms.Operator in
    exact Submonoid.subset_closure ⟨_, ⟨⟨x, rfl⟩, c.map cast_to_complex⟩,
      (NormedSpace.map_exp cast_to_complex cast_to_complex.toLinearMap.continuous_of_finiteDimensional _).symm⟩
  exact ⟨fun ⟨_, u, v⟩ => ⟨_, lift_mul_reflection_lift_homomorphism (lift_of_exponential p x) u, by rw [map_mul]; exact mul_mem (k x c) v⟩, fun ⟨_, u, v⟩ => ⟨_, by
    simpa only [← mul_assoc, L.ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (L.exp_delta_mul_exp_neg_delta (ad D.L ℝ x)), one_mul] using lift_mul_reflection_lift_homomorphism (lift_of_exponential p (-x)) u, by
    rw [map_mul]; exact mul_mem (k _ (by rw [rho_linear_map_apply, map_neg]; exact c.neg_right)) v⟩⟩
theorem mem_open_map_mul (hy : y ∈ D.X) (ty : ∀ i, integrality_conditions_main (t i) y = y) (trace_sequence : ∀ v ∈ D.pp y, (∀ i, integrality_conditions_main (t i) v = -v) → v = 0) {s : Finset ℂ}
    {P : ℂ → sq_matrix m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, good_pair_structure_good_pair_approximation (cast_to_complex (over_morphism_component_properties a)) l (P l) ∧ ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l') {l₀ l : ℂ}
    (h₀ : l₀ ∈ s) (d : ∀ i, (cast_to_complex (shifted_vector_descent_approximation_framework ρ z y) * (P l₀ * cast_to_complex (over_morphism_component_properties (e i)))).trace ≠ (cast_to_complex (shifted_vector_descent_approximation_framework ρ z y) * (P l₀ * cast_to_complex (over_morphism_component_properties (e (i + 1))))).trace)
    (i) (h : l ∈ s) : ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' is_symplectic_form ρ z y), Commute B (cast_to_complex (over_morphism_component_properties a)) → ∃ v, v ≠ 0 ∧
      cast_to_complex (over_morphism_component_properties a) *ᵥ v = l • v ∧ cast_to_complex (over_morphism_component_properties (e i)) *ᵥ v = v ∧ cast_to_complex (shifted_vector_descent_approximation_framework ρ z y) *ᵥ v = ε • v ∧ cast_to_complex (over_morphism_component_properties (e (i + 1))) *ᵥ B *ᵥ v = 0 := by
  have exp_decay_factor : ∀ i, cast_to_complex (over_morphism_component_properties (e i)) * cast_to_complex (over_morphism_component_properties (e i)) = cast_to_complex (over_morphism_component_properties (e i)) := fun i => by rw [← map_mul, rational_to_real_embedding_preserves, ← map_mul, (p.inv i).2.2.2.1]
  have perm_cond_apply := fun l h i => (hs l h).1.mapped_G_satisfies_condition ((idempotent_commutes_with_a p i).map cast_to_complex)
  have id : ∀ l ∈ s, ∀ i, P l * cast_to_complex (over_morphism_component_properties (e i)) * (P l * cast_to_complex (over_morphism_component_properties (e i))) = P l * cast_to_complex (over_morphism_component_properties (e i)) := fun l h i => by
    rw [(perm_cond_apply l h i).mul_mul_mul_comm, exp_decay_factor, (hs l h).1.mul (hs l h).1]
  have mv : ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, ∀ i, (P l * cast_to_complex (over_morphism_component_properties (e i))).map σ = P l' * cast_to_complex (over_morphism_component_properties (e i)) := fun l' h' =>
    ((hs l h).2 l' h').imp fun σ k i => by
      subst k; rw [Matrix.map_mul, rational_matrix_fixed_by_ring_endomorphism, ((hs l h).1.map σ (rational_matrix_fixed_by_ring_endomorphism σ a)).eq (hs _ h').1]
  have tr : ∀ i, (s.card : ℂ) * (P l * cast_to_complex (over_morphism_component_properties (e i))).trace = (e 0).rank := fun i => by
    rw [show (e 0).rank = (e i).rank by fin_cases i; exacts [rfl, p.cross.1], ← (rank_preserved_under_complexification _).1, ← hensel_lemma_holds (exp_decay_factor i), ← nsmul_eq_mul,
      ← Finset.sum_const]
    conv_rhs => rw [← one_mul (cast_to_complex _), ← s1, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun l' h' => by
      obtain ⟨σ, k⟩ := mv l' h'
      rw [hensel_lemma_holds (id l h i), hensel_lemma_holds (id l' h' i), ← k, LT.M.rank_preserved_under_field_map]
  have j_sigma_mul_epsilon_sigma : ∀ i, Commute (shifted_vector_descent_approximation_framework ρ z y) (over_morphism_component_properties (e i)) := fun i => (commute_with_z_from_a_and_rho p (idempotent_commutes_with_a p i) (by
    have := (of_lb_and p i ((2 : ℝ)⁻¹ • y)).symm
    rwa [rational_to_real_embedding_preserves (1 + _), map_add, map_one, mulVec_smul, add_mulVec, one_mulVec, show rat_matrix_to_real_matrix (t i) *ᵥ y = y from ty i, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero] at this)).symm
  have cp : ∀ l ∈ s, ∀ i T, Commute T (over_morphism_component_properties a) → Commute T (over_morphism_component_properties (e i)) → Commute (cast_to_complex T) (P l * cast_to_complex (over_morphism_component_properties (e i))) := fun l h i T u v =>
    ((hs l h).1.mapped_G_satisfies_condition (u.map cast_to_complex)).mul_right (v.map cast_to_complex)
  have ja := (commute_with_z_from_a_and_rho p (.refl _) (commute_representation_with_a p y).symm).symm
  obtain ⟨σ, k⟩ := mv l₀ h₀
  have V := adic_complete_add_hom_zero (real_cast_bound_at_level ρ) (fun x y => ⟨_, (congrArg cast_to_complex (representation_preserves_commutator_commuting_element_lifts p x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩) σ
    (fun k => by change (cast_to_complex (linear_map_from_basis ρ _)).map σ = cast_to_complex (linear_map_from_basis ρ _); rw [representation_map_on_basis_vector, rational_matrix_fixed_by_ring_endomorphism]) (id l h i) (id l h (i + 1))
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h)) ((tr i).trans (tr _).symm)) (j := cast_to_complex (shifted_vector_descent_approximation_framework ρ z y))
  simp only [k] at V
  obtain ⟨ε, e1, e2⟩ := prop_to_sign (S := is_symplectic_form ρ z y) (fun _ ⟨⟨x, u⟩, v⟩ => ⟨v, fun t => ⟨⟨t • x, u ▸ map_smul _ t x⟩, v.smul_right t⟩⟩) (id l h i)
    (cp l h i _ ja (j_sigma_mul_epsilon_sigma i)) (by
      rw [← (perm_cond_apply l h i).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sq, show shifted_vector_descent_approximation_framework ρ z y ^ 2 * _ = _ from (p.two i y hy (ty i)).1,
        map_neg, neg_mul]) (cp l h _ _ ja (j_sigma_mul_epsilon_sigma _)) fun B b => V (cp l₀ h₀ _ _ ja (j_sigma_mul_epsilon_sigma _)) (cp l₀ h₀ _ _ ja (j_sigma_mul_epsilon_sigma _)) (d i) (fun x => by
      obtain ⟨w, c, rfl, u, v⟩ := c_vertex_element p hy trace_sequence x
      exact ⟨w (i + 1), c, w i, by fin_cases i <;> simp <;> abel, cp l₀ h₀ _ _ (commute_representation_with_a p _) (u _), v.map cast_to_complex,
        cp l₀ h₀ _ _ (commute_representation_with_a p _) (u _)⟩) B (Submonoid.closure_mono (Set.image_mono (Set.sep_subset _ _)) b)
  refine ⟨ε, e1, fun B b c => (e2 B b).imp fun v ⟨v0, v1, v2, v3⟩ => ⟨v0, ?_, ?_, v2, ?_⟩⟩
  · rw [← v1, mulVec_mulVec, ← mul_assoc, (hs l h).1.1, smul_mul_assoc, smul_mulVec]
  · rw [← v1, mulVec_mulVec, ← (perm_cond_apply l h i).eq, ← mul_assoc, exp_decay_factor]
  · rwa [← (perm_cond_apply l h _).eq, ← mulVec_mulVec, mulVec_mulVec v, ← ((hs l h).1.mapped_G_satisfies_condition c).eq, ← mulVec_mulVec, ← v1, mulVec_mulVec v,
      ← mul_assoc, (hs l h).1.mul (hs l h).1, v1] at v3
end almost_complex_lattice_automorphic.descent_approximation_framework.spectral_analytic_decomposition
