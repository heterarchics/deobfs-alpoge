import Proofs.abelian_variety_heights_2
import Proofs.lattice_span_closure
set_option autoImplicit false

open CategoryTheory theta_abelian_variety_heights.P.field_data

theorem theta_abelian_variety_heights.P.gen (main_result_3_2 : theta_abelian_variety_heights.good_height_property) (hul : theta_abelian_variety_heights.submodule_lattice_property) (pointwise_subset_of_family_eq : theta_abelian_variety_heights.subgroup_from_local_data) (pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability) : theta_abelian_variety_heights.property_extension := by
  intro K _ A m c s S ⟨n₀, n0, den⟩ p n pp sum_of_coefficients P hP
  obtain ⟨H, ϑ, t1, -, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, -⟩ := s.emb.coefficient_true_branch
  have b := s.emb.base
  choose ad eqv h_pushforward_stability N hN using fun f : {f : has_injective_code A // IsMonHom f} => pushforward_lattice_stability_instance K A m c s f.1 f.2
  let φ : {f : has_injective_code A // IsMonHom f} → main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup A := fun f => .mk' (push f.1) (ad f)
  have hN' : ∀ f z P, (z, P) ∈ s.u → ((N f).mulVecLin z, φ f P) ∈ s.u := hN
  obtain ⟨U, n₁, n1, u1, primrec_snd_unpair⟩ := hul _ _ s.e s.Λ s.u b _ H s.y (AddSubgroup.closure (up A '' S)) ⟨ϑ, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩
  have s1 := sub_2 (fun f => (N f).mulVecLin) φ U b.ker.1 hN'
  have s2 := bound_span (fun f => (N f).mulVecLin) U u1
  have top := pointwise_subset_of_family_eq _ _ s.e s.Λ s.u b _ H ϑ s.y _ (n₁ * n₀) t1 t2 bound_on_bind_one_pow_height_bound_parameters symplectic_action_implies_matrix_en (mul_ne_zero n1 n0) (fun z hz => Submodule.span_mono s1 (s2 z hz)) fun a e q hq =>
    ((main_result_3_2 K A m c).2.2 s.y s.emb.main_result_3_2).2.2.2.2 {Q | n₀ • Q ∈ theta_abelian_variety_heights.module S} den a e q (by
      rintro _ ⟨Q, hQ, rfl⟩
      refine hq _ (of_target (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.mvpoly_eq_sum_monomials_from_support (up A '' S) n₁ (fun z a ha h => (primrec_snd_unpair z a h).2 (AddSubgroup.subset_closure ha)) n₀ _ ?_)
      rw [← map_nsmul]
      refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le ((AddSubgroup.closure {b | ∃ f, ∃ c ∈ up A '' S, b = φ f c}).comap (up A))).2 ?_ hQ)
      rintro _ ⟨R, hR, f, hf, rfl⟩
      exact AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨⟨f, hf⟩, _, ⟨R, hR, rfl⟩, h_pushforward_stability ⟨f, hf⟩ R⟩))
  obtain ⟨z, hz⟩ := b.mvpoly_eq_sum_monomials_from_support P
  have hl : n • z ∈ s.Λ := (b.ker.1 _).1 (by
    have h := nsmul_mem hz n
    rwa [Prod.smul_mk, hP] at h)
  obtain ⟨k, var_index_eq, hk⟩ := saturation_2 s.Λ b.lattice_span.1 b.lattice_span.2 _ (fun w hw => (s1 hw).2) _ hl (s2 _ (top.ge Submodule.mem_top))
  refine last_active_index (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.ker.2 b.tor _ pp sum_of_coefficients (fun f z a n' h1 h2 h3 h4 => ?_) hz hP var_index_eq hk
  apply AddSubgroup.subset_closure
  exact ⟨f.1, a, n', f.2, (primrec_snd_unpair z a h2).1 h1, h3, h4, rfl⟩
