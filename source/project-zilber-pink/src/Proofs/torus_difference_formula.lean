import Proofs.unimodular_form_orbit_bound
import Proofs.lie_subalgebra_weight_data
import Proofs.nullspace_rank_one_update
import Proofs.root_step_index_equivariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.R
open Matrix almost_complex_lattice_automorphic.Lie LieAlgebra Finset

theorem torus_difference_formula : main_inductive_step_property := fun 𝔤 _ _ _ _ H r b 𝔥 red ne ⟨μ, m, m0⟩ ad_orthogonality => by
  obtain ⟨κ, _, B, w, W⟩ := exists_weight_data b
  obtain ⟨R, rfl, va⟩ := lie_algebra_basis_extension b B W.span_covers_top W.tor W.inj (fun i => W.ex (basis_vector_is_reduced i)) (base_supp_preimage_exists b) fun _ => W.is_lift_unique
  have eval_shift_hom := base_supp_surjective b
  have basis_product := fun x => rho_bounded_iff_weight_bounded (x := x) W.scaling_factor_existence fun _ => W.ex
  have z_j_not_in_T : ∀ x ∈ onepoint_image_finset_probabilistic_independence_bounds b 𝔥, x ∈ R.T 𝔥 := fun x ⟨_, z, a, p⟩ => show R.int_weight_to_lie x ∈ 𝔥 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ x fun i =>
    smul_left_injective ℂ (b.sl2 i).e_ne_zero ((b.baseSupp_apply_smul_e i _).trans
      ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1
  have key : ∀ {N}, positive_definite_form_structure b.A N → ∀ i j, b.A i j = -1 → ∃ k, R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0 := fun fin_sum_inclusion i j q => by
    obtain ⟨v, v1, v2⟩ : ∃ v, local_solution_data_group_action_analytic_solution b.A v ∧ v ⬝ᵥ μ = 0 := by
      by_contra! c
      have p := m.1 _ (reduce_preserves_reduced (basis_vector_is_reduced i) j)
      have := c _ (reduce_preserves_reduced (basis_vector_is_reduced i) j)
      have := c _ (basis_vector_is_reduced i); have := c _ (basis_vector_is_reduced j); have := bounded_coordinates m.1 i; have := bounded_coordinates m.1 j
      simp only [reduce_dot_product, single_one_vecMul, row_apply, q, single_dotProduct, abs_le] at *
      omega
    obtain ⟨k, rfl⟩ := W.ex v1
    exact ⟨k, fun z => by simpa [z] using fin_sum_inclusion.is_root_implies_self_pairing_two v1, v2⟩
  have core := fun {N} (fin_sum_inclusion : positive_definite_form_structure b.A N) i j q => triangular_group_structure.index_type_constructor (R := R) red.1 (fun z a c => red.2.1 z a fun y k => by
    rw [← lie_skew, c y k, neg_zero]) (fun I _ s => (IsSimple.eq_bot_or_eq_top (⟨I, fun {x z} a => s x trivial z a⟩ : LieIdeal ℂ 𝔤)).imp
      (congrArg LieSubmodule.toSubmodule) fun z _ _ => z.ge trivial) ne ⟨z_j_not_in_T μ m, (basis_product μ).2 m.1, m0⟩ (key fin_sum_inclusion i j q).choose_spec
  have nm : ∀ {N}, positive_definite_form_structure b.A N → seminorm_structure b.A (local_solution_data_group_action_analytic_solution b.A) := fun fin_sum_inclusion => ⟨eval_shift_hom.two, fin_sum_inclusion.pos, ⟨fin_sum_inclusion.is_root_implies_self_pairing_two, fin_sum_inclusion.unit_dot_product_implies_local_solution_data⟩⟩
  have rc : ∀ P : (Fin r → ℤ) → Prop, (∀ i, P (Pi.single i 1)) → (∀ v i, P v → P (v - Pi.single i ((v ᵥ* b.A) i))) →
      ∀ v, local_solution_data_group_action_analytic_solution b.A v → P v := fun P a c v => reduced_by_induction a c
  have is : ∀ {n} {M : Matrix (Fin n) (Fin n) ℤ}, Is b.A M → Mᵀ = M → ∃ e : Fin r ≃ Fin n, b.A = M.submatrix e e ∧
      #{k | R.ω k = 0} = n ∧ ∃ N, positive_definite_form_structure b.A N := fun ⟨e, q⟩ s =>
    have q' := (reindex e e).eq_symm_apply.2 q
    ⟨e, q', W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _)), exists_positive_definite_form eval_shift_hom (by rw [q']; exact congrArg (submatrix · e e) s)⟩
  obtain q | q | ⟨l, q⟩ := (abelian_property_unconditional r b.A _ eval_shift_hom (fun _ a => a.1) ⟨μ, m, m0⟩).resolve_left ad_orthogonality
  · obtain ⟨e, q, c, N, fin_sum_inclusion⟩ := is q (by decide)
    exact core fin_sum_inclusion (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      exponential_map_on_endomorphisms e6_root_system_verified.1 e (by rw [← q]; exact nm fin_sum_inclusion) (by rw [← q]; exact rc) W.scaling_factor_existence (fun _ => W.ex) W.inj c
      (.inl ⟨rfl, rfl, by rw [e6_root_system_verified.2]⟩)⟩)
  · obtain ⟨e, q, c, N, fin_sum_inclusion⟩ := is q (by decide)
    exact core fin_sum_inclusion (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      exponential_map_on_endomorphisms e7_root_system_verified.1 e (by rw [← q]; exact nm fin_sum_inclusion) (by rw [← q]; exact rc) W.scaling_factor_existence (fun _ => W.ex) W.inj c
      (.inr ⟨rfl, rfl, by rw [e7_root_system_verified.2]⟩)⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 3 := ⟨r - 4, by omega⟩
  obtain ⟨d, energy_vector⟩ := d_type_cartan_factorization_property (n + 1)
  generalize matrix_degree_bounded (n + 1) = M₀ at d energy_vector
  obtain ⟨e, q, -, N, fin_sum_inclusion⟩ := is q (by rw [d, transpose_mul, transpose_transpose])
  refine core fin_sum_inclusion (e.symm 0) (e.symm 1) (by simp [q, CartanMatrix.D]) (.inr ?_)
  have q' : b.A = M₀.submatrix e id * (M₀.submatrix e id)ᵀ := by rw [q, d]; rfl
  have V_intersect_E_trivial : ∀ v, (v ∘ e) ᵥ* M₀.submatrix e id = v ᵥ* M₀ := fun v => by
    rw [submatrix_vecMul_equiv, Function.comp_assoc, e.self_comp_symm]; rfl
  obtain ⟨P, p1, p2, two_pow_le_ack_three, ⟨ϖ, pow_four_le_two_pow, ad_H_is_diagonalizable⟩, hecke_Hv_satisfies_condition⟩ := nonzero_derivation_exists (M := M₀.submatrix e id) (ρ := local_solution_data_group_action_analytic_solution b.A) (O := weight_lattice_closure b.A) (fun P ϖ m o a c => by
    rw [← q'] at c
    induction o with
    | z => exact a
    | s m i _ h => exact c m i h) (by rw [← q']; exact nm fin_sum_inclusion) 0 fun i j => let ⟨⟨v, a⟩, w, c⟩ := energy_vector i j
      ⟨⟨_, (V_intersect_E_trivial v).trans a⟩, _, (V_intersect_E_trivial w).trans c⟩
  have complement_wrt_subalgebra_sup : ∀ {ϖ}, ϖ ≠ 0 ∧ bounded_by_rho (local_solution_data_group_action_analytic_solution b.A) ϖ → is_fundamental_weight b.A ϖ := fun a => ⟨a.1, fin_sum_inclusion.sym.symm ▸ a.2⟩
  obtain ⟨x, x1, c0_prime_bound⟩ : ∃ x ∈ onepoint_image_finset_probabilistic_independence_bounds b 𝔥, ¬ paired_relation_structure b.A _ x := by_contra fun c => ad_orthogonality ⟨_, complement_wrt_subalgebra_sup two_pow_le_ack_three, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  obtain ⟨x', n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ : ∃ x ∈ onepoint_image_finset_probabilistic_independence_bounds b 𝔥, ¬ paired_relation_structure b.A _ x := by_contra fun c => ad_orthogonality ⟨_, complement_wrt_subalgebra_sup pow_four_le_two_pow, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  refine ⟨{x | x ∈ R.T 𝔥 ∧ decision_tree_structure R.ω x ∧ Even (P 0 ⬝ᵥ x)}, fun _ a => a.1, ⟨x, ⟨z_j_not_in_T x x1, (basis_product x).2 x1.1, (hecke_Hv_satisfies_condition x x1.1).1 c0_prime_bound⟩,
    fun z => c0_prime_bound fun _ _ _ _ => by simp [z]⟩, fun _ a => a.2.1, fun v y ⟨e, f, t⟩ x a c => ⟨sub_mem a.1 (zsmul_mem t.omega_T_property.1 _), c, ?_⟩,
    cartan_subalgebra_inclusion p1 (fun x a => ⟨a.1, (hecke_Hv_satisfies_condition x ((basis_product x).1 a.2.1)).2 a.2.2⟩) (z_j_not_in_T x' n0_times_c0_cubed_bound) (ad_H_is_diagonalizable x' n0_times_c0_cubed_bound.1 delta_le_v0_times_two_pow_T)⟩
  obtain ⟨s, ρ, s1, s2, cancellation_mod_three⟩ := M.modular_instance 𝔤 H _ b _ (complement_wrt_subalgebra_sup two_pow_le_ack_three)
  rw [dotProduct_sub, dotProduct_smul]
  refine a.2.2.sub (Even.mul_left (sl2_triple_parity p1 p2 s2 (h := b.h) (fun v => ?_) (o := Pi.single ⟨0, (s1 0).2 .z⟩ 1) (by simp)
    (fun j => ?_) t.t) _)
  · rw [← q', va _ _ (h_prime_has_base_supp (b := b) v), AddSubmonoidClass.coe_finset_sum]; rfl
  rw [← (b.sl2 j).lie_e_f, s2, (cancellation_mod_three j).2, (cancellation_mod_three j).1]
  refine (congrArg (· *ᵥ _) (M.shift_matrix_commutator_diagonal eval_shift_hom.two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.nilpotent_power_bounded_norm (complement_wrt_subalgebra_sup two_pow_le_ack_three).2 ((s1 _).1 o)) j)).trans ?_
  rw [diagonal_mulVec_single, zero_vecMul, sub_zero, ← Pi.single_smul, smul_eq_mul]

end almost_complex_lattice_automorphic.LT.R
