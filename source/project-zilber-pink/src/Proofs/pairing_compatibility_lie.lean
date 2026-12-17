import Proofs.block_diagonal_reindex

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open Matrix almost_complex_lattice_automorphic.L
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {U : nat_le_mul_class D.n} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {G : nat_le_mul_class E.n}

theorem linear_map_commutes_with_pairing (φ : ℝ →ₗ[ℚ] ℚ) (a : vec_2 D.n ℝ) (b : vec_2 D'.n ℝ) : φ ∘ vec_concat e a b = vec_concat e (φ ∘ a) (φ ∘ b) := sum_embedding_map_commutes a b φ
theorem matrix_eq_of_map_linear_eq {n : ℕ} {a b : vec_2 n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub]; exact sub_eq_zero.2 (congrFun (h φ) i))
variable (e α) in
def mul_vec_linear_map_function_class_preservation_and_block_diagonal_maps : vec_2 D.n ℚ →ₗ[ℚ] vec_2 E.n ℚ := (matrix_sum_linear_map ℚ e).comp (LinearMap.id.prod α.mulVecLin)
theorem mem_saturated_char (g : fast_growing_structure e U α G) {a : vec_2 D.n ℚ} {b : vec_2 D'.n ℚ} : vec_concat e a b ∈ G ↔ a ∈ U ∧ b = α *ᵥ a :=
  (g _).trans ⟨fun ⟨x, c, q⟩ => by
    obtain ⟨rfl, rfl⟩ := (sum_embedding_injective a x b (α *ᵥ x)).1 q
    exact ⟨c, rfl⟩, fun ⟨c, q⟩ => ⟨a, c, by rw [q]; rfl⟩⟩
theorem pairing_in_span_group_iff (g : fast_growing_structure e U α G) {a : vec_2 D.n ℝ} {b : vec_2 D'.n ℝ} : vec_concat e a b ∈ real_span_lie G ↔ a ∈ real_span_lie U ∧ b = map_to_real_x α *ᵥ a := by
  simp only [L.toR_mem_span_toR, linear_map_commutes_with_pairing, mem_saturated_char g, forall_and, ← qlinear_map_matrix_vecMul_commute]
  exact and_congr_right fun _ => ⟨matrix_eq_of_map_linear_eq, fun q _ => by rw [q]⟩
theorem pp_pair_iff_mem_prod (h : is_product_embedding e) {y a : vec_2 D.n ℝ} {y₁ b : vec_2 D'.n ℝ} : vec_concat e a b ∈ E.pp (vec_concat e y y₁) ↔ a ∈ D.pp y ∧ b ∈ D'.pp y₁ := by
  constructor
  · rintro ⟨z, q⟩
    obtain ⟨u, v, rfl⟩ := sumElimReindex_surjective e z
    rw [mulVecLin_apply, product_adjoint_mul_compat h, sum_embedding_injective] at q
    exact ⟨⟨u, q.1⟩, v, q.2⟩
  · rintro ⟨⟨u, rfl⟩, v, rfl⟩
    exact ⟨vec_concat e u v, product_adjoint_mul_compat h _ _ _ _⟩
theorem witness_condition_characterization (h : is_product_embedding e) (g : fast_growing_structure e U α G) {y : vec_2 D.n ℝ} {y₁ : vec_2 D'.n ℝ} : E.compatible_tau_lie G (vec_concat e y y₁) ↔ D.compatible_tau_lie U y ∧ y₁ ∈ D'.X ∧
    ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
      ad D'.L ℝ y₁ *ᵥ int_to_rat_coe (α *ᵥ x) = map_to_real_x α *ᵥ (ad D.L ℝ y *ᵥ int_to_rat_coe x) := by
  constructor
  · rintro ⟨a, b, c⟩
    have b' := fun x (u : x ∈ U) x' (u' : x' ∈ U) =>
      (mem_saturated_char g).1 (product_adjoint_mul_compat h x x' _ _ ▸ b _ ((mem_saturated_char g).2 ⟨u, rfl⟩) _ ((mem_saturated_char g).2 ⟨u', rfl⟩))
    have c' : ∀ x ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe x ∈ real_span_lie U ∧ ad D'.L ℝ y₁ *ᵥ int_to_rat_coe (α *ᵥ x) = map_to_real_x α *ᵥ (ad D.L ℝ y *ᵥ int_to_rat_coe x) := fun x u => by
      have := c _ ((mem_saturated_char g).2 ⟨u, rfl⟩)
      rwa [block_diag_rat_cast, product_adjoint_mul_compat h, pairing_in_span_group_iff g] at this
    exact ⟨⟨((product_domain_iff h _ _).1 a).1, fun x u x' u' => (b' x u x' u').1, fun x u => (c' x u).1⟩, ((product_domain_iff h _ _).1 a).2,
      fun x u => ⟨fun x' u' => (b' x u x' u').2.symm, (c' x u).2⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨(product_domain_iff h _ _).2 ⟨a.1, b⟩, fun z u z' u' => ?_, fun z u => ?_⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      obtain ⟨x', v', rfl⟩ := (g z').1 u'
      rw [indicator_eq_sum, indicator_eq_sum, product_adjoint_mul_compat h, mem_saturated_char g]
      exact ⟨a.2.1 x v x' v', ((c x v).1 x' v').symm⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      rw [indicator_eq_sum, block_diag_rat_cast, product_adjoint_mul_compat h, pairing_in_span_group_iff g]
      exact ⟨a.2.2 x v, (c x v).2⟩

theorem direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence := by
  intro D D' E e h
  have to_onnf_abbrev : ∀ U α, fast_growing_structure e U α (U.map (mul_vec_linear_map_function_class_preservation_and_block_diagonal_maps e α)) := fun U α z => ⟨fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩, fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩⟩
  let p : vec_2 E.n ℚ →ₗ[ℚ] vec_2 D.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inl i)
  let p' : vec_2 E.n ℚ →ₗ[ℚ] vec_2 D'.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inr i)
  have hp : ∀ a b, p (vec_concat e a b) = a := sumElimReindex_inl_recovers_x
  have hp' : ∀ a b, p' (vec_concat e a b) = b := sumElimReindex_inr_recovers_xprime
  refine ⟨fun U α => ⟨_, to_onnf_abbrev U α⟩, fun G z => ?_, fun U α G g => ⟨?_, fun _ _ => pairing_in_span_group_iff g, fun y y₁ => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (p.comp G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨w, a⟩ q => by
      obtain ⟨u, v, rfl⟩ := sumElimReindex_surjective e w
      obtain rfl : u = 0 := (hp u v).symm.trans q
      obtain rfl : v = 0 := z v a
      exact Subtype.ext block_diag_zero)
    have k : ∀ u v, vec_concat e u v ∈ G → LinearMap.toMatrix' (p'.comp (G.subtype.comp s)) *ᵥ u = v := fun u v a => by
      have := congrArg (fun w : G => p' w.1) (LinearMap.congr_fun hs ⟨_, a⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, hp', LinearMap.id_apply] at this
      rw [← toLin'_apply, toLin'_toMatrix']
      exact this
    refine ⟨G.map p, LinearMap.toMatrix' (p'.comp (G.subtype.comp s)), fun w => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨u, v, rfl⟩ := sumElimReindex_surjective e w
      exact ⟨u, ⟨_, a, hp u v⟩, by rw [k u v a]; rfl⟩
    · rintro ⟨_, ⟨w', a, rfl⟩, rfl⟩
      obtain ⟨u, v, rfl⟩ := sumElimReindex_surjective e w'
      rwa [hp, k u v a]
  · obtain rfl : G = U.map (mul_vec_linear_map_function_class_preservation_and_block_diagonal_maps e α) := Submodule.ext fun z => (g z).trans (to_onnf_abbrev U α z).symm
    exact (Submodule.equivMapOfInjective _ (fun a b q => ((sum_embedding_injective _ _ _ _).1 q).1) U).finrank_eq.symm
  rw [indicator_eq_sum]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, b⟩ := (witness_condition_characterization h g).1 t.1
    refine ⟨⟨a, fun V s l x u => ?_⟩, b⟩
    refine hp x (α *ᵥ x) ▸ t.2 (V.comap p) (fun z c z' c' => ?_) (fun z c => ?_) ((mem_saturated_char g).2 ⟨u, rfl⟩)
    · obtain ⟨v, w, rfl⟩ := sumElimReindex_surjective e z
      obtain ⟨v', w', rfl⟩ := sumElimReindex_surjective e z'
      rw [Submodule.mem_comap, hp] at c c'
      rw [product_adjoint_mul_compat h, Submodule.mem_comap, hp]
      exact s v c v' c'
    · obtain ⟨v, w, rfl⟩ := sumElimReindex_surjective e z
      refine L.toR_mem_span_toR.2 fun φ => ?_
      rw [linear_map_commutes_with_pairing, Submodule.mem_comap, hp]
      exact L.toR_mem_span_toR.1 (l ⟨((pairing_in_span_group_iff g).1 c.1).1, ((pp_pair_iff_mem_prod h).1 c.2).1⟩) φ
  · have fiber_norm_scaling := (witness_condition_characterization h g).2 ⟨t.1.1, t.2⟩
    refine ⟨fiber_norm_scaling, fun V s l z u => ?_⟩
    obtain ⟨x, v, rfl⟩ := (g z).1 u
    refine (t.1.2 (U ⊓ V.comap (mul_vec_linear_map_function_class_preservation_and_block_diagonal_maps e α)) (fun a c a' c' => ⟨t.1.1.2.1 a c.1 a' c'.1, ?_⟩) (fun a c => ?_) v).2
    · have := s _ c.2 _ c'.2
      change ad E.L ℚ (vec_concat e a (α *ᵥ a)) *ᵥ vec_concat e a' (α *ᵥ a') ∈ V at this
      rwa [product_adjoint_mul_compat h, ← (t.2.2 a c.1).1 a' c'.1] at this
    · have k : ∀ b ∈ real_span_lie U, ad D'.L ℝ y₁ *ᵥ (map_to_real_x α *ᵥ b) = map_to_real_x α *ᵥ (ad D.L ℝ y *ᵥ b) := fun b d => by
        have := bounded_lattice_approximation.ad_mulVec_mem_extension fiber_norm_scaling ((pairing_in_span_group_iff g).2 ⟨d, rfl⟩)
        rw [product_adjoint_mul_compat h, pairing_in_span_group_iff g] at this
        exact this.2
      have m : vec_concat e a (map_to_real_x α *ᵥ a) ∈ real_span_lie V := l ⟨(pairing_in_span_group_iff g).2 ⟨c.1, rfl⟩, (pp_pair_iff_mem_prod h).2 ⟨c.2, -(map_to_real_x α *ᵥ (ad D.L ℝ y *ᵥ a)), by
        rw [mulVecLin_apply, mulVec_neg, k _ (bounded_lattice_approximation.ad_mulVec_mem_extension t.1.1 c.1), ad_y_squared_neg_one t.1.1.1 c.2, mulVec_neg, neg_neg]⟩⟩
      refine L.toR_mem_span_toR.2 fun φ => ⟨L.toR_mem_span_toR.1 c.1 φ, ?_⟩
      have := L.toR_mem_span_toR.1 m φ
      rwa [linear_map_commutes_with_pairing, qlinear_map_matrix_vecMul_commute] at this

end almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
