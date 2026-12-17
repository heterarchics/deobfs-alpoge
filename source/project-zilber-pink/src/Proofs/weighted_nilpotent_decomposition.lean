import Proofs.bruhat_decomposition
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {ν ρ : Fin l → ℤ} {Λ Λ' : lie_algebra_basis_structure l} {S : Set (Fin l → ℤ)} {g g' M : sq_matrix n R} {y d : vec_2 n R} {w w' : integer_vector_equiv l}

theorem Std.exists_nonneg_weight_vector (σ : Std H) (Λ ρ ν) : ∃ ω ∈ transform_submonoid H Λ, ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin n × Fin n => H.wt p.1 ⬝ᵥ ρ * H.wt p.2 ⬝ᵥ ν
  obtain ⟨_, ⟨ω, h, rfl⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ ω ∈ transform_submonoid H Λ, ∑ a, H.wt a ⬝ᵥ ρ * ω (H.wt a) ⬝ᵥ ν = z)
    ⟨∑ _a : Fin n, M, by
      rintro _ ⟨ω, h, rfl⟩
      exact Finset.sum_le_sum fun a _ => by obtain ⟨b, e⟩ := (σ.submonoid_element_properties h).1 _ ⟨a, rfl⟩; exact e ▸ hM (a, b)⟩ ⟨_, 1, one_mem _, rfl⟩
  refine ⟨ω, h, fun v p => ?_⟩
  obtain ⟨i, rfl⟩ := p.1
  obtain ⟨j, m, μ, c⟩ := σ.sub_module_action_property p.spectrum_ncard
  have := max_bound_bounded_arithmetic_instances_3_2 _ ⟨_, mul_mem h (generator_membership c p.2.1), rfl⟩
  simp only [Module.End.mul_apply, reflection_map_apply_x, map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_comm (_ ⬝ᵥ ρ) (_ ⬝ᵥ μ), sub_le_self_iff] at this
  exact (mul_nonneg_iff_of_pos_left (by have := c.root_string_dot_product_identity ρ; have := mul_pos c.to_nat_primrec p.2.2; omega)).1 this
theorem Std.weight_function_extensionality_algebraic_group_decomposition (σ : Std H) (h : ∀ b, w (H.wt b) = w' (H.wt b)) : w = w' := AddEquiv.ext fun v => by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by obtain ⟨b, e⟩ := σ.base.1 k; rw [map_zsmul, map_zsmul, ← e, h]
theorem Std.admissible_decomposition (σ : Std H) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R {0}) : ∃ t, ad H.L R y = digit_weighted_with_piecewise_gamma H t := by
  choose s hs using σ.base.1
  refine ⟨fun k => ∑ i, y i * H.L.c i (s k) (s k), (ad_of_zero_weight_is_diagonal hy).trans (congrArg _ (funext fun a => ?_))⟩
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨t, ht⟩ := σ.linear_combination_of_evaluations (y := Pi.single i 1) (single_in_vanishing (S := {0}) f)
  have e : ∀ a, (H.L.c i a a : ℝ) = ∑ k, H.wt a k * t k := fun a => by simpa [ad_single_basis_image, digit_weighted_with_piecewise_gamma, dotProduct] using congrFun₂ ht a a
  rw [show H.L.c i a a = ∑ k, H.wt a k * H.L.c i (s k) (s k) from Int.cast_injective (α := ℝ) (by simp [e, hs, Pi.single_apply])]
  simp [Finset.mul_sum, mul_left_comm]
theorem conjugation_preserves_weighted_group (δ : graded_hopf_algebra_structure H R) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (h : spanning_communicator_condition H w g) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (hΛ : ∀ b, H.wt b ∈ Λ → w (H.wt b) ∈ Λ') {k} (hk : k ∈ G H Λ ⊤) : g * k * g' ∈ G H Λ' ⊤ :=
  have e' := mul_eq_one_comm.1 e
  have q : ∀ a b, g * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by simp only [mul_assoc, ← mul_assoc g' g, e', one_mul]
  differential_order.induction_on_G (P := fun k => g * k * g' ∈ G H Λ' ⊤) (fun u _ => torus_in_group_G (δ.tor ((hm.mul (differential_order.diagonal_is_weyl_group_element u)).mul (hm.action_preserves_membership e))
      ((q _ _).trans (by rw [differential_order.diagonal_inv, mul_one, e])) (fun a b f => (h.mul (differential_order.torus_weight_shifted_refl (differential_order.diagonal_in_full_torus u))).mul (h.action_preserves_membership e) a b
        (by simpa [sub_eq_zero] using f)) fun _ => trivial))
    (fun i a b c _ => by
      obtain ⟨j, f⟩ := hw i
      rw [h.conj hm a f, mul_assoc, e, mul_one]
      exact root_elem_in_group_G (f ▸ (map_ne_zero_iff w w.injective).2 a) (f ▸ hΛ i b) trivial) (fun a b c d => q a b ▸ mul_mem c d) hk
theorem power_preserves_nilpotent_set (h : M - diagonal d ∈ approx_condition_A H R (positive_dot_set ρ)) (k : ℕ) : M ^ k - diagonal d ^ k ∈ approx_condition_A H R (positive_dot_set ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M ^ (k + 1) - diagonal d ^ (k + 1) = (M ^ k - diagonal d ^ k) * (M - diagonal d) + (M ^ k - diagonal d ^ k) * diagonal d +
      diagonal d ^ k * (M - diagonal d) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact add_mem (add_mem (weight_support_mul ih h fun v a w b => (add_pos a b).trans_eq (add_dotProduct v w ρ).symm)
      (weight_support_mul ih (diagonal_mem_unipotent_submonoid (S := {0}) rfl d) (by rintro v a _ rfl; rwa [add_zero])))
      (weight_support_mul (diagonal_pow d k ▸ diagonal_mem_unipotent_submonoid (S := {0}) rfl _) h (by rintro _ rfl v a; rwa [zero_add]))
theorem element_in_set_is_nilpotent (h : M ∈ approx_condition_A H R (positive_dot_set ρ)) : IsNilpotent M := by
  have h0 : M ∈ approx_condition_A H R (tower_10_pow_100 Set.univ ρ 0) := weight_support_monotone h fun _ a => ⟨trivial, a⟩
  have : ∀ k, M ^ (k + 1) ∈ approx_condition_A H R (tower_10_pow_100 Set.univ ρ k) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact product_in_filtration_algebraic_group_decomposition (S := Set.univ) (j := k) (k := 0) (fun _ _ _ _ => trivial) ih h0
  obtain ⟨k, hk⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  exact ⟨k + 1, Matrix.ext fun a b => this k a b fun c => c.2.not_ge (Int.toNat_le.1 (hk (a, b)))⟩
theorem decompose_weighted_element (r : PerfectoidData H ⊤ ρ) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R (differential_matrix_data ρ)) : ∃ h ∈ vanishing_submodule_algebraic_group_decomposition H R {0}, y - h ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ρ) := by
  obtain ⟨v, a, b, c⟩ := nearest_vanishing_decomp (H := H) {0} y
  refine ⟨v, a, neg_sub v y ▸ neg_mem fun i f => (em (H.wt i = 0)).elim (fun e => b i (not_not.2 e)) fun e => ?_⟩
  exact sub_mem (c _ hy) hy i fun t => f (lt_of_le_of_ne t (r i e trivial).symm : 0 < H.wt i ⬝ᵥ ρ)
theorem hypothesis_structure_nonzero_weights.nilpotent_ad_implies_weighted [IsReduced R] (γ : hypothesis_structure_nonzero_weights H R) (r : PerfectoidData H ⊤ ρ) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R (differential_matrix_data ρ)) (h : IsNilpotent (ad H.L R y)) : y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set ρ) := by
  obtain ⟨v, a, b⟩ := decompose_weighted_element r hy
  obtain ⟨k, hk⟩ := h
  have := ad_vanishing_in_weight_support b
  rw [ad_subtractive_simultaneous_diagonalization_lie, ad_of_zero_weight_is_diagonal a] at this
  rwa [γ.inj ((ad_of_zero_weight_is_diagonal a).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero ⟨k, by
    simpa [hk, diagonal_pow] using power_preserves_nilpotent_set this k s s (by simp [positive_dot_set])⟩))), sub_zero] at b
theorem hypothesis_structure_nonzero_weights.nilpotent_ad_zero_weight_implies_zero [IsReduced R] (γ : hypothesis_structure_nonzero_weights H R) (hy : y ∈ vanishing_submodule_algebraic_group_decomposition H R {0}) (h : IsNilpotent (ad H.L R y)) : y = 0 :=
  γ.inj ((ad_of_zero_weight_is_diagonal hy).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero (h.imp fun k hk => by
    simpa [ad_of_zero_weight_is_diagonal hy, diagonal_pow] using congrFun₂ hk s s))))
theorem hypothesis_structure_nonzero_weights.multidim_character_sum (γ : hypothesis_structure_nonzero_weights H R) (h : ∀ a, -H.wt a ∉ S → (almost_complex_lattice_automorphic.transpose_relation H.L R *ᵥ y) a = 0) : y ∈ vanishing_submodule_algebraic_group_decomposition H R S := by
  obtain ⟨v, v1, v2, -⟩ := nearest_vanishing_decomp (H := H) S y
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.transpose_relation) (a₂ := 0) (funext fun a => ?_) : v - y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  exact (em _).elim (fun f => a1_2 v2 (not_not.2 f)) fun f => by rw [mulVec_sub, Pi.sub_apply, a1_2 v1 f, h a f, sub_zero]
theorem inverse_det_in_subring (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (v y : vec_2 n R) : (g *ᵥ v) ⬝ᵥ transpose_relation H.L R *ᵥ y = v ⬝ᵥ transpose_relation H.L R *ᵥ g' *ᵥ y := by
  conv_rhs => rw [← hm.transpose_relation e, mulVec_mulVec, mul_assoc, e, mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem group_action_preserves_nilpotent_ad (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (h : IsNilpotent (ad H.L R y)) : IsNilpotent (ad H.L R (g *ᵥ y)) :=
  h.imp fun k hk => by rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (hm y) k).eq, hk, mul_zero, zero_mul]
variable (H R) in
def isomorphism_data_affine_map_intertwining : Prop := ∀ (f : Fin l → Fin n) a b k, (H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k ≠ 0 →
  IsUnit (((H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k : ℤ) : R)
theorem factorial_invertibility_implies_unit_weights : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → isomorphism_data_affine_map_intertwining H R :=
  (Finite.exists_le fun p : (Fin l → Fin n) × Fin n × Fin n × Fin l =>
    ((H.wt p.2.1 - H.wt p.2.2.1 ᵥ* of fun j => H.wt (p.1 j)) p.2.2.2).natAbs).imp fun _ h _ e _ _ u f a b k z =>
      is_unit_mod_p_adic u z ((h (f, a, b, k)).trans e)

variable {k : Type} [Field k] {g g' : sq_matrix n k}
theorem hypothesis_structure_nonzero_weights.auxiliary_schwarz_lemma (γ : hypothesis_structure_nonzero_weights H k) {W : Submodule k (vec_2 n k)} {y} (h : ∀ v, (∀ w ∈ W, w ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation H.L k *ᵥ v = 0) → y ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation H.L k *ᵥ v = 0) :
    y ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun f hf => by
  obtain ⟨v, boolean_component_weight⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.transpose_relation) fun i => f (Pi.single i 1)
  have : ∀ w, w ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation H.L k *ᵥ v = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp only [boolean_component_weight, dotProduct, map_smul, smul_eq_mul]
  exact this y ▸ h v fun w a => (this w).trans ((Submodule.mem_dualAnnihilator f).1 hf w a)
theorem unit_separated_ring.weight_relation_via_integer_matrix (γ : unit_separated_ring H k) (μ : isomorphism_data_affine_map_intertwining H k) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (p : g' ∈ peirce_condition H k {0}) :
    ∃ V : Matrix (Fin l) (Fin l) ℤ, ∀ a b, g a b ≠ 0 → H.wt a = H.wt b ᵥ* V := by
  choose s hs using γ.constant_direction_field.base.1
  choose f hf using fun j => differential_order.invertible_matrix_nonzero_column e (s j)
  refine ⟨of fun j => H.wt (f j), fun a b h => sub_eq_zero.1 (funext fun i => by_contra fun z => (μ f a b i z).ne_zero ?_)⟩
  obtain ⟨y, hy⟩ := γ.ad_surjective (ad_commutes_with_diag (Pi.single i 1))
  obtain ⟨t, ht⟩ := γ.constant_direction_field.admissible_decomposition (p y fun _ => γ.support_function_set (hy ▸ diag_in_weight_zero_space _))
  have q : ∀ a b, g a b ≠ 0 → (H.wt a i : k) = ∑ j, H.wt b j * t j := fun a b h => mul_left_cancel₀ h (by
    have := congrFun₂ (hm (g' *ᵥ y)) a b
    rw [mulVec_mulVec, e, one_mulVec, ← hy, ht, digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, mul_diagonal, diagonal_mul, dotProduct_single_one] at this
    exact (mul_comm _ _).trans this.symm)
  simp [vecMul, dotProduct, q a b h, q _ _ (hf _), hs, Pi.single_apply]
theorem unit_separated_ring.monomial_two_var (γ : unit_separated_ring H k) (μ : isomorphism_data_affine_map_intertwining H k) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (p : g ∈ peirce_condition H k {0}) (p' : g' ∈ peirce_condition H k {0}) : ∃ w, spanning_communicator_condition H w g := by
  obtain ⟨V, h⟩ := γ.weight_relation_via_integer_matrix μ hm e p'
  obtain ⟨V', h'⟩ := γ.weight_relation_via_integer_matrix μ (hm.action_preserves_membership e) (mul_eq_one_comm.1 e) p
  have v : V' * V = 1 := Matrix.ext fun i j => by
    obtain ⟨a, ha⟩ := γ.constant_direction_field.base.1 i
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ e a a)).trans_ne (by simp))
    have := h a b (left_ne_zero_of_mul hb)
    rw [h' b a (right_ne_zero_of_mul hb), vecMul_vecMul, ha, single_one_vecMul] at this
    exact (congrFun this j).symm.trans (by simp [Pi.single_apply, one_apply, eq_comm])
  exact ⟨⟨⟨(· ᵥ* V), (· ᵥ* V'), fun a => by simp [mul_eq_one_comm.1 v], fun a => by simp [v]⟩, fun a b => add_vecMul V a b⟩,
    fun a b f => by_contra fun z => f (h a b z)⟩
theorem hypothesis_structure_nonzero_weights.decompose_into_nilpotent_orthogonal (γ : hypothesis_structure_nonzero_weights H k) (r : PerfectoidData H ⊤ ρ) {Q P : Submodule k (vec_2 n k)} (coordinate_cell : ∀ z ∈ Q, IsNilpotent (ad H.L k z))
    (o' : ∀ v, (∀ w ∈ Q, w ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation H.L k *ᵥ v = 0) → v ∈ P) {h} (h0 : h ∈ vanishing_submodule_algebraic_group_decomposition H k {0}) : ∃ y, y - h ∈ vanishing_submodule_algebraic_group_decomposition H k (positive_dot_set ρ) ∧ y ∈ P := by
  have o : ∀ v, (∀ w ∈ vanishing_submodule_algebraic_group_decomposition H k (positive_dot_set ρ), w ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation H.L k *ᵥ v = 0) → v ∈ vanishing_submodule_algebraic_group_decomposition H k (differential_matrix_data ρ) := fun v a => γ.multidim_character_sum fun b c => by
    simpa using a _ (single_in_vanishing (b := b) (by simpa [differential_matrix_data, positive_dot_set] using c))
  obtain ⟨z, a, y, b, c⟩ := Submodule.mem_sup.1 (γ.auxiliary_schwarz_lemma (y := h) (W := vanishing_submodule_algebraic_group_decomposition H k (positive_dot_set ρ) ⊔ vanishing_submodule_algebraic_group_decomposition H k (differential_matrix_data ρ) ⊓ P) fun v boolean_component_weight => by
      obtain ⟨p, p1, q, q_bracket_bound, rfl⟩ := Submodule.mem_sup.1 (γ.auxiliary_schwarz_lemma (y := v) (W := vanishing_submodule_algebraic_group_decomposition H k (positive_dot_set ρ) ⊔ Q)
        fun t ht => (dot_product_symmetry _ _).trans (boolean_component_weight t (Submodule.mem_sup_right ⟨o t fun w a => ht w (Submodule.mem_sup_left a),
          o' _ fun w a => ht _ (Submodule.mem_sup_right a)⟩)))
      have p2 : p ∈ vanishing_submodule_algebraic_group_decomposition H k (differential_matrix_data ρ) := fun i a => p1 i fun b => a (le_of_lt b : 0 ≤ H.wt i ⬝ᵥ ρ)
      have := add_mem p1 (γ.nilpotent_ad_implies_weighted r ((add_mem_cancel_left p2).1
        (o _ fun w a => boolean_component_weight w (Submodule.mem_sup_left a))) (coordinate_cell q q_bracket_bound))
      exact Finset.sum_eq_zero fun a _ => (em (H.wt a = 0)).elim (fun c => mul_eq_zero_of_right _ (a1_2 this (by simp [c, positive_dot_set])))
        fun c => mul_eq_zero_of_left (h0 a c) _)
  exact ⟨y, by rw [← c, sub_add_cancel_right]; exact neg_mem a, b.2⟩
theorem hypothesis_structure_nonzero_weights.weight_nnratio (γ : hypothesis_structure_nonzero_weights H k) (r : PerfectoidData H ⊤ ρ) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) {h} (h0 : h ∈ vanishing_submodule_algebraic_group_decomposition H k {0}) :
    ∃ y, y - h ∈ vanishing_submodule_algebraic_group_decomposition H k (positive_dot_set ρ) ∧ g' *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H k (differential_matrix_data ρ) :=
  γ.decompose_into_nilpotent_orthogonal r (Q := (vanishing_submodule_algebraic_group_decomposition H k (positive_dot_set ρ)).map g.mulVecLin) (P := (vanishing_submodule_algebraic_group_decomposition H k (differential_matrix_data ρ)).comap g'.mulVecLin)
    (by rintro _ ⟨q, a, rfl⟩; exact group_action_preserves_nilpotent_ad hm e (element_in_set_is_nilpotent (ad_vanishing_in_weight_support a))) (fun v a => γ.multidim_character_sum fun b c => by
      rw [← single_one_dotProduct b (_ *ᵥ _)]
      exact (inverse_det_in_subring hm e _ v).symm.trans (a _ ⟨_, single_in_vanishing (b := b) (by simpa [differential_matrix_data, positive_dot_set] using c), rfl⟩)) h0
theorem unit_separated_ring.existence_of_decomposition_in_double_coset (γ : unit_separated_ring H k) (μ : isomorphism_data_affine_map_intertwining H k) (r : PerfectoidData H ⊤ ρ) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (p : g' ∈ peirce_condition H k Λ)
    (p' : g' ∈ peirce_condition H k (Λ : Set _)ᶜ) : ∃ u ∈ p_adic_field_data H Λ ⊤ ρ, ∃ u' ∈ p_adic_field_data H Λ ⊤ ρ, ∃ w, spanning_communicator_condition H w (u * g * u') := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.at_4
  obtain ⟨y0_in_domain_X, x1, c0_prime_bound⟩ := γ.weight_nnratio r hm e h0
  obtain ⟨y, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, -⟩ := nearest_vanishing_decomp (H := H) Λ y0_in_domain_X
  have z0 : ∀ {h : vec_2 n k}, h ∈ vanishing_submodule_algebraic_group_decomposition H k {0} → h ∈ vanishing_submodule_algebraic_group_decomposition H k Λ := fun a b c => a b fun f => c (f ▸ zero_mem Λ)
  have def_delta_weighted_term := p y n0_times_c0_cubed_bound
  have y2 : g' *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H k (differential_matrix_data ρ) := fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_cancel y y0_in_domain_X, mulVec_add, Pi.add_apply, c0_prime_bound a f, p' _ delta_le_v0_times_two_pow_T a (not_not.2 t), add_zero]) (def_delta_weighted_term a)
  obtain ⟨u, u1, double_submodule_via_product⟩ := γ.galois_image_membership (Λ := Λ) (ν := ρ) (y := y) hd h0 (fun a f => d1 a (filtration_element_nonzero_algebraic_group_decomposition f)) fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_sub_cancel y y0_in_domain_X, Pi.add_apply, x1 a fun b => f ⟨t, b⟩, delta_le_v0_times_two_pow_T a (not_not.2 t), add_zero]) (sub_mem n0_times_c0_cubed_bound (z0 h0) a)
  obtain ⟨u', triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := γ.U_has_inverses u1
  have m1 := (γ.up_positive_definite_criterion.1 u1).1.mul hm
  have e1 := differential_order.product_of_inverses u4 e
  have h_zero_set_cover : (u * g) *ᵥ g' *ᵥ y = h := by rw [mulVec_mulVec, mul_assoc, e, mul_one, double_submodule_via_product]
  generalize g' *ᵥ y = y at y2 h_zero_set_cover def_delta_weighted_term
  obtain ⟨h', a1, a2⟩ := decompose_weighted_element r y2
  obtain ⟨t, ht⟩ := γ.constant_direction_field.admissible_decomposition a1
  have d2 : ∀ a, 0 < H.wt a ⬝ᵥ ρ → IsUnit ((fun j => (H.wt a j : k)) ⬝ᵥ t) := fun a f => by
    have st : ∀ v ∈ vanishing_submodule_algebraic_group_decomposition H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ}, (ad H.L k y).mulVecLin v ∈ vanishing_submodule_algebraic_group_decomposition H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ} := fun v b =>
      mulVec_composite_vanishing (ad_vanishing_in_weight_support y2) b fun p c q f => (le_add_of_nonneg_of_le c f).trans_eq (add_dotProduct p q ρ).symm
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L k y).mulVecLin.restrict st)).2
      fun v z => Subtype.ext (by
        have integer_matrix_one := m1.commutator_x y v
        rw [show ad H.L k y *ᵥ v.1 = 0 from congrArg Subtype.val z, mulVec_zero, h_zero_set_cover, hd] at integer_matrix_one
        have total_scale : (u * g) *ᵥ v.1 ∈ vanishing_submodule_algebraic_group_decomposition H k {0} := fun b c => (d1 b c).mul_right_eq_zero.1 ((mulVec_diagonal _ _ b).symm.trans (congrFun integer_matrix_one b).symm)
        have power_p_minus_one_in_closure := γ.nilpotent_ad_zero_weight_implies_zero total_scale (group_action_preserves_nilpotent_ad m1 e1 (element_in_set_is_nilpotent (ρ := ρ) (ad_vanishing_in_weight_support fun b c => v.2 b fun p => c (f.trans_le p))))
        rw [← one_mulVec v.1, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, power_p_minus_one_in_closure, mulVec_zero]; rfl)) ⟨_, single_in_vanishing (b := a) (le_refl (H.wt a ⬝ᵥ ρ))⟩
    have := mulVec_composite_vanishing (S'' := {v | H.wt a ⬝ᵥ ρ < v ⬝ᵥ ρ}) (ad_vanishing_in_weight_support a2) v1
      (fun p c q f => (lt_add_of_pos_of_le c f).trans_eq (add_dotProduct p q ρ).symm) a (lt_irrefl (H.wt a ⬝ᵥ ρ))
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, show ad H.L k y *ᵥ v = Pi.single a 1 from congrArg Subtype.val v2, ht, digit_weighted_with_piecewise_gamma, Pi.sub_apply, mulVec_diagonal,
      Pi.single_eq_same, sub_eq_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  obtain ⟨v, v1, v2⟩ := γ.galois_image_membership (Λ := Λ) (ν := ρ) (y := y) ht a1 (fun a f => d2 a f.2) fun a f =>
    (em (H.wt a ∈ Λ)).elim (fun t => a2 a fun b => f ⟨t, b⟩) (sub_mem def_delta_weighted_term (z0 a1) a)
  obtain ⟨v', v3, bound_g_by_beta_J, height_one_spectrum_at_five⟩ := γ.U_has_inverses v1
  have double_poly_map := m1.mul (γ.up_positive_definite_criterion.1 v3).1
  have e2 := differential_order.product_of_inverses e1 height_one_spectrum_at_five
  have q := double_poly_map h'
  rw [← v2, mulVec_mulVec, mul_assoc _ v' v, height_one_spectrum_at_five, mul_one, h_zero_set_cover, v2, ht, hd, digit_weighted_with_piecewise_gamma] at q
  have q' := congrArg (fun M => v * (g' * u') * M * (v * (g' * u'))) q
  simp only [← mul_assoc (v * (g' * u')) (u * g * v'), mul_eq_one_comm.1 e2, one_mul] at q'
  rw [mul_assoc _ (diagonal d * _), mul_assoc (diagonal d), e2, mul_one] at q'
  have d0 : ∀ a, H.wt a = 0 → d a = 0 := fun a f => by
    obtain ⟨s, hs⟩ := γ.constant_direction_field.admissible_decomposition h0
    simp [congrFun (diagonal_injective (hd.symm.trans hs)) a, f, dotProduct]
  refine ⟨u, u1, v', v3, γ.monomial_two_var μ double_poly_map e2 (stabilizer_char.2 fun a b p f => (d1 a p).mul_right_eq_zero.1 ?_) (stabilizer_char.2 fun a b p f => ?_)⟩
  · simpa [show H.wt b = 0 from f, dotProduct, -mul_eq_zero] using (congrFun₂ q a b).symm
  · have := congrFun₂ q' a b
    rw [mul_diagonal, diagonal_mul, d0 b f, mul_zero] at this
    refine (IsUnit.mul_right_eq_zero ?_).1 this
    obtain ⟨j, _, _, c⟩ := γ.constant_direction_field.sub_module_action_property p
    exact (r a p trivial).lt_or_gt.elim (fun z => by simpa [c.neg_2, dotProduct] using d2 j (by simpa [c.neg_2] using z)) (d2 a)
theorem unit_separated_ring.valuation_membership_property_algebraic_group_decomposition (γ : unit_separated_ring H k) (δ : graded_hopf_algebra_structure H k) (hg : g ∈ G H Λ ⊤) (h : spanning_communicator_condition H w g) : eval_grid_pair w ∈ transform_submonoid H Λ := by
  obtain ⟨u, a, s, ⟨b, w', c, d⟩, u', f, e⟩ := γ.bruhat_decomposition_gauss (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) hg
  obtain ⟨v, v1, -, v2⟩ := γ.U_has_inverses a
  obtain rfl := δ.joint_condition_transfer (γ.group_G_le_weight_submonoid hg).1 (by simpa only [map_zero] using h.eval_shift_hom 0) b c v1 f (by rw [e, ← mul_assoc, ← mul_assoc, v2, one_mul])
  rwa [γ.constant_direction_field.weight_function_extensionality_algebraic_group_decomposition (w := w) (w' := w') fun b => ?_]
  obtain ⟨a, ha⟩ := differential_order.invertible_matrix_nonzero_column (γ.G_has_inverses hg).choose_spec.2.1 b
  exact (not_not.1 (mt (h a b) ha)).symm.trans (not_not.1 (mt (c a b) ha))

end almost_complex_lattice_automorphic.algebraic_group_decomposition
