import Proofs.bounded_degree_growth
import Proofs.subgroup_projection_pairing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.automorphic_torus_weight
open Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out)

variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {k l : ℕ} {f g : vec_2 D.n ℝ → ℂ}
variable (Γ k f) in
def function_definable_alt : Prop := f ∈ product_height D ∧ hensel_structure D Γ k f ∧ shift_le_out D k f
theorem function_definable_alt.mul (a : function_definable_alt Γ k f) (b : function_definable_alt Γ l g) : function_definable_alt Γ (k + l) (f * g) := by
  obtain ⟨C, c⟩ := matrix_bounded_iff_entrywise.1 a.2.2
  obtain ⟨C', c'⟩ := matrix_bounded_iff_entrywise.1 b.2.2
  refine ⟨mul_mem a.1 b.1, fun γ u y v => ?_, matrix_bounded_iff_entrywise.2 ⟨C * C', fun y v => ?_⟩⟩
  · rw [Pi.mul_apply, a.2.1 γ u y v, b.2.1 γ u y v, Pi.mul_apply, pow_add, mul_mul_mul_comm]
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem function_definable_alt.pow (a : function_definable_alt Γ k f) (n : ℕ) : function_definable_alt Γ (k * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨pow_mem a.1 0, fun _ _ _ _ => by simp, 1, fun _ _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a
variable (Γ) in
structure compatible_family_truncated_gauge_approximation where
  k : ℕ
  ι : Type
  [fin : Finite ι]
  u : ι → vec_2 D.n ℝ → ℂ
  pos : 0 < k
  box_projection_property : ∀ i, function_definable_alt Γ k (u i)
attribute [instance] compatible_family_truncated_gauge_approximation.fin
def compatible_family_truncated_gauge_approximation.nonvanishing (F : compatible_family_truncated_gauge_approximation Γ) : Prop := ∀ y ∈ D.X, ∃ i, F.u i y ≠ 0
theorem of_card_le_r (v : p_adic_data_structure) (s : series_convergence_and_nonvanishing) (ar : galois_scheme_definitions D.L D.y₀ Γ) : ∃ F : compatible_family_truncated_gauge_approximation Γ, F.nonvanishing := by
  have h := compatible_structure_canonical_family v ar
  obtain ⟨_, ⟨F, rfl⟩, m⟩ := h.n.wf (range fun F : compatible_family_truncated_gauge_approximation Γ => {x ∈ D.X | ∀ f ∈ range F.u, f x = 0})
    ⟨_, ⟨1, Empty, Empty.elim, one_pos, fun i => i.elim⟩, rfl⟩ (by
      rintro _ ⟨F, rfl⟩
      exact ⟨_, range_subset_iff.2 fun i => ⟨F.k, (F.box_projection_property i).1.1, (F.box_projection_property i).2⟩, rfl⟩)
  refine ⟨F, fun x u => by_contra fun n => ?_⟩
  obtain ⟨a, b⟩ := s D Γ h.g1
  obtain ⟨Q, -, e, e0, b⟩ := b x u
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := b _ (const_mem_bounded_diff_on 1)
  obtain ⟨j, ring_int_embedding, c1, c2⟩ := ((Filter.eventually_gt_atTop 0).and ((k_leq_R_bound one_ne_zero).and
    ((Filter.tendsto_id.const_mul_atTop' e0).eventually (a _ bound_iterated)))).exists
  have w := mul_pos e0 ring_int_embedding
  refine pow_ne_zero F.k c1 ((m ⟨⟨F.k * (e * j), Option F.ι, fun o => o.elim (_ ^ F.k) fun i => F.u i ^ (e * j), mul_pos F.pos w, fun o => ?_⟩, rfl⟩
    (fun y t => ⟨t.1, forall_mem_range.2 fun i => pow_eq_zero_iff w.ne' |>.1 (t.2 _ ⟨some i, rfl⟩)⟩)
    ⟨u, forall_mem_range.2 fun i => by_contra fun z => n ⟨i, z⟩⟩).2 _ ⟨none, rfl⟩)
  cases o
  exacts [mul_comm F.k _ ▸ function_definable_alt.pow ⟨c2.1, c2.2.1, c2.2.2.1⟩ _, (F.box_projection_property _).pow _]

theorem restrict_upper : conditions_imply_approximation_property := fun v s D Γ ar => by
  obtain ⟨E, e, h⟩ := prime_span_is_prime D D
  obtain ⟨Δ, g, local_trivialization⟩ := product_extension_exists h v ar ar
  have b := compatible_structure_canonical_family v local_trivialization
  have g1 := (compatible_structure_canonical_family v ar).g1
  let Z : compatible_family_truncated_gauge_approximation Γ → Set (vec_2 E.n ℝ) := fun F => {z | ∃ x ∈ D.X, ∃ y ∈ D.X, z = vec_concat e x y ∧ ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y}
  have mZ : ∀ F x y, vec_concat e x y ∈ Z F → ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y := fun F x y ⟨x', _, y', _, q, r⟩ => by
    obtain ⟨rfl, rfl⟩ := (mem_pair_set_iff (Z := {x'}) (V := {y'})).1 ⟨x', rfl, y', rfl, q⟩
    exact r
  obtain ⟨_, ⟨F, ne, rfl⟩, m⟩ := b.n.wf (Z '' {F | F.nonvanishing}) (Nonempty.image Z (of_card_le_r v s ar)) (by
    rintro _ ⟨F, -, rfl⟩
    refine (b.cl _).2 ⟨automorphic_forms.complex_factorization.separation_iff_pointwise.2 ⟨fun _ ⟨x, s, y, t, k, _⟩ => k ▸ (product_domain_iff h x y).2 ⟨s, t⟩, fun p t n => ?_⟩,
      closure_eq_invariant_set.2 fun γ m _ ⟨x, s, y, t, k, r⟩ => ?_⟩
    · obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e p
      obtain ⟨i, j, n⟩ : ∃ i j, F.u i x * F.u j y ≠ F.u j x * F.u i y := by
        by_contra! z
        exact n ⟨x, ((product_domain_iff h x y).1 t).1, y, ((product_domain_iff h x y).1 t).2, rfl, z⟩
      refine ⟨_, (product_height E).sub_mem ((product_height E).mul_mem (left_inclusion_preserves_class h v.ch (F.box_projection_property i).1) (right_inclusion_preserves_class h v.ch (F.box_projection_property j).1))
        ((product_height E).mul_mem (left_inclusion_preserves_class h v.ch (F.box_projection_property j).1) (right_inclusion_preserves_class h v.ch (F.box_projection_property i).1)), ?_, fun _ ⟨x, _, y, _, k, r⟩ => ?_⟩
      · simpa only [Pi.sub_apply, Pi.mul_apply, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, sub_ne_zero] using n
      · simp only [k, Pi.sub_apply, Pi.mul_apply, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, r i j, sub_self]
    obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    refine ⟨_, group_action_preserves_subset v.lv (g1 i) s, _, group_action_preserves_subset v.lv (g1 j) t, k ▸ action_pair_decompose _ _ _ _, fun p q => ?_⟩
    rw [(F.box_projection_property p).2.1 α i x s, (F.box_projection_property q).2.1 α i x s, (F.box_projection_property p).2.1 β j y t, (F.box_projection_property q).2.1 β j y t, mul_mul_mul_comm, r, mul_mul_mul_comm])
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin F.ι
  refine ⟨r, F.k, fun y i => F.u (q.symm i) y, ⟨fun i => ⟨(F.box_projection_property _).1, (F.box_projection_property _).2.1⟩, fun y u z => (ne y u).elim fun i n => n (by
    simpa using congrFun z (q i)), fun x s y t ⟨c, _, p⟩ => by_contra fun n => ?_⟩, fun i => (F.box_projection_property _).2.2⟩
  obtain ⟨f, f_i_nonzero, f1, f2⟩ := (v.embed_to_r_vector D Γ g1).2.2 y t {x} (singleton_subset_iff.2 s) (finite_singleton x) n
  obtain ⟨l, l_fixes_vector_c⟩ := id f_i_nonzero
  let G : compatible_family_truncated_gauge_approximation Γ := ⟨F.k * l + F.k, Option F.ι × F.ι, fun o => (o.1.elim (f ^ F.k) fun i => F.u i ^ l) * F.u o.2, Nat.add_pos_right _ F.pos,
    fun ⟨o, j⟩ => function_definable_alt.mul (by
      cases o
      exacts [mul_comm F.k l ▸ function_definable_alt.pow ⟨(v.embed_to_r_vector D Γ g1).1 f_i_nonzero, l_fixes_vector_c.2⟩ _, (F.box_projection_property _).pow _]) (F.box_projection_property j)⟩
  have nz : ∀ {i y}, F.u i y ≠ 0 → F.u i y ^ l * F.u i y ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ z) z
  have key := mZ G x y (m ⟨G, fun y u => (ne y u).elim fun i z => ⟨(some i, i), nz z⟩, rfl⟩ (fun _ ⟨x, s, y, t, k, w⟩ => ⟨x, s, y, t, k, fun i j => by
    obtain ⟨a, a0⟩ := ne x s
    obtain ⟨b, index_three⟩ := ne y t
    have w_of_EE_identity : F.u a x ^ l * F.u a x * (F.u b y ^ l * F.u b y) = _ * (F.u a y ^ l * F.u a y) := w (some a, a) (some b, b)
    have w_of_WEx_identity : F.u a x ^ l * F.u i x * (F.u a y ^ l * F.u j y) = F.u a x ^ l * F.u j x * (F.u a y ^ l * F.u i y) := w (some a, i) (some a, j)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l a0) (left_ne_zero_of_mul (right_ne_zero_of_mul (w_of_EE_identity ▸ mul_ne_zero (nz a0) (nz index_three))))) ?_
    rw [mul_mul_mul_comm, w_of_WEx_identity, mul_mul_mul_comm]⟩) ⟨x, s, y, t, rfl, fun i j => by
    have p : ∀ i, F.u i y = c * F.u i x := fun i => by simpa using congrFun p (q i)
    rw [p i, p j]; ring⟩)
  obtain ⟨a, a0⟩ := ne x s
  obtain ⟨j, ring_int_embedding⟩ := ne y t
  have w : F.u a x ^ l * F.u a x * (f y ^ F.k * F.u j y) = f x ^ F.k * F.u j x * _ := key (some a, a) (none, j)
  rw [f2 x rfl, zero_pow F.pos.ne', zero_mul, zero_mul] at w
  exact mul_ne_zero (nz a0) (mul_ne_zero (pow_ne_zero _ f1) ring_int_embedding) w

end almost_complex_lattice_automorphic.derivation_basis_structure.automorphic_torus_weight
