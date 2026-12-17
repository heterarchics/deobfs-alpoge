import Proofs.scaled_factorization_equivariance
import Proofs.bounded_complex_properties_2
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.evaluation_ideal_algebraicity
open Filter Topology Function Set
section
variable {A Y I : Type} [TopologicalSpace A] [TopologicalSpace Y] [T2Space Y] [Finite I]
theorem unit_eigenvalue_nonzero {f g : A → Y} {a : A} (c : ContinuousAt f a) (c' : ContinuousAt g a) (n : f a ≠ g a) : ∀ᶠ b in 𝓝 a, f b ≠ g b :=
  (c.prodMk c').eventually (isClosed_diagonal.isOpen_compl.mem_nhds n)
theorem commutator_x {f : A → Y} {r : A → I → Y} {a : A} {i : I} (c : ContinuousAt f a) (c' : ContinuousAt r a) (j : Injective (r a))
    (m : ∀ᶠ b in 𝓝 a, f b ∈ range (r b)) (e : r a i = f a) : ∀ᶠ b in 𝓝 a, r b i = f b := by
  filter_upwards [m, eventually_all.2 fun l => eventually_all.2 fun n : l ≠ i => unit_eigenvalue_nonzero (continuousAt_pi.1 c' l) c (e ▸ j.ne n)] with b ⟨l, p⟩ q
  rwa [show l = i from by_contra fun n => q l n p] at p
theorem block_to_move_alt {Z : A → Set Y} (h : ∀ a, ∃ r : A → I → Y, ∀ᶠ b in 𝓝 a, ContinuousAt r b ∧ Injective (r b) ∧ Z b = range (r b)) :
    IsCoveringMap fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1 := fun a => by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨r, hr⟩ := h a
  obtain ⟨U, u, o, m⟩ := eventually_nhds_iff.1 hr
  choose fintype_index hx using fun e : (fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => (u _ e.2).2.2.le e.1.2
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I) ⟨inferInstance, U, m, o, o.preimage (by fun_prop),
    ⟨⟨fun e => (⟨_, e.2⟩, fintype_index e), fun q => ⟨⟨(q.1, r q.1 q.2), (u _ q.1.2).2.2.ge ⟨_, rfl⟩⟩, q.1.2⟩,
      fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (hx e))), fun q => Prod.ext rfl ((u _ q.1.2).2.1 (hx ⟨⟨(q.1, r q.1 q.2), _⟩, q.1.2⟩))⟩,
    Continuous.prodMk (by fun_prop) ((IsLocallyConstant.iff_eventually_eq _).2 fun e => ?_).continuous,
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_prod_of_discrete_right.2 fun i =>
      continuous_iff_continuousAt.2 fun x => (continuousAt_pi.1 (u _ x.2).1 i).comp continuousAt_subtype_val)) _) _⟩, fun _ => rfl⟩
  exact (commutator_x (f := fun e : (fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => e.1.1.2) (r := fun e => r e.1.1.1) (by fun_prop)
    ((u _ e.2).1.comp_of_eq (by fun_prop) rfl) (u _ e.2).2.1 (.of_forall fun e => ⟨_, hx e⟩) (hx e)).mono
      fun e' q => (u _ e'.2).2.1 ((hx e').trans q.symm)
end

theorem monomial_two_var : analytic_selection_on_convex_set := fun e σ I _ _ ⟨i₀⟩ Ω S o c h => by
  classical
  obtain rfl | ⟨w, hw⟩ := Ω.eq_empty_or_nonempty
  · exact ⟨0, fun _ => False.elim, fun _ => False.elim⟩
  have := c.contractibleSpace ⟨w, hw⟩
  have := o.locallyPathConnectedSpace
  have matrix_map_subtype := block_to_move_alt (I := I) (Z := fun a : Ω => S a) fun a => by
    obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := h a a.2
    refine ⟨fun b i => g i b, (continuousAt_subtype_val.eventually ((eventually_all.2 fun i => (g1 i).eventually_analyticAt).and
      ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun n : i ≠ j =>
        unit_eigenvalue_nonzero (g1 i).continuousAt (g1 j).continuousAt (g2.ne n)).and eta2_over_eta3_cubed))).mono fun b k => ⟨continuousAt_pi.2 fun i =>
          (k.1 i).continuousAt.comp continuousAt_subtype_val, fun i j q => by_contra fun n => k.2.1 i j n q, k.2.2⟩⟩
  obtain ⟨g, -, -, eta2_over_eta3_cubed⟩ := h w hw
  obtain ⟨F, -, zmod_two⟩ := (matrix_map_subtype.existsUnique_continuousMap_lifts (.id Ω) ⟨w, hw⟩ ⟨(⟨w, hw⟩, g i₀ w), eta2_over_eta3_cubed.self_of_nhds.ge ⟨i₀, rfl⟩⟩ rfl).exists
  obtain ⟨f, hf⟩ : ∃ f : (Fin e → ℂ) → σ → ℂ, ∀ a : Ω, f a = (F a).1.2 := ⟨fun v => if k : v ∈ Ω then (F ⟨v, k⟩).1.2 else 0, fun a => dif_pos a.2⟩
  have m : ∀ v ∈ Ω, f v ∈ S v := fun v k => (hf ⟨v, k⟩).symm ▸ (congrArg (fun a : Ω => S a) (congrFun zmod_two ⟨v, k⟩)).le (F ⟨v, k⟩).2
  have cf : ContinuousOn f Ω := continuousOn_iff_continuous_restrict.2 ((show Continuous fun a => (F a).1.2 by fun_prop).congr
    fun a => (hf a).symm)
  refine ⟨f, fun v k => ?_, m⟩
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := h v k
  obtain ⟨i, q⟩ := eta2_over_eta3_cubed.self_of_nhds.le (m v k)
  exact (g1 i).congr (commutator_x (r := fun b i => g i b) (cf.continuousAt (o.mem_nhds k)) (continuousAt_pi.2 fun i => (g1 i).continuousAt) g2
    (by filter_upwards [eta2_over_eta3_cubed, o.mem_nhds k] with b x y using x.le (m b y)) q)

theorem schwarz_lemma_for_polynomials : ramsey_type_neighbor_existence := fun σ _ R t S E b n l hS hE h a m => by
  classical
  let G (s : ℕ) (c : Fin s → σ → ℂ) : Prop := (∀ i, S (c i)) ∧ ∀ i j, i ≠ j → ¬ E (c i, c j)
  have ex : ∃ s, ∀ c, ¬ G (s + 1) c := ⟨t, fun c k => let ⟨i, j, p, q⟩ := h c k.1; k.2 i j p q⟩
  obtain ⟨s, s1, s2, c, hc⟩ : ∃ s ≤ t, (∀ c, ¬ G (s + 1) c) ∧ ∃ c, G s c := by
    refine ⟨Nat.find ex, Nat.find_min' ex fun c k => let ⟨i, j, p, q⟩ := h c k.1; k.2 i j p q, Nat.find_spec ex, ?_⟩
    cases e : Nat.find ex with
    | zero => exact ⟨0, finZeroElim, finZeroElim⟩
    | succ s => simpa using Nat.find_min ex (e ▸ s.lt_succ_self)
  have bound_iterated : growth_param_conditions (A 1 R) := gl_scaling_invariance.tower_one_lower_bound b
  have up : ∀ j, R ≤ A j R := fun j => K.P.bound_A_monotone j R
  have c0 : ∀ r, to_lex_ordering ℂ Unit ≤ r := fun r => by simp [to_lex_ordering, derivation_basis_structure.ι]
  have c1 : to_lex_ordering ℂ (σ → ℂ) ≤ R := by simpa [to_lex_ordering, derivation_basis_structure.ι] using n
  have c2 : to_lex_ordering ℂ (Fin s → σ → ℂ) ≤ A 1 R := by simpa [to_lex_ordering, derivation_basis_structure.ι] using gl_scaling_invariance.filter_mul_step b (j := 0) (s1.trans l) n
  have abs_le_one_cases : to_lex_ordering ℂ (Unit × (Fin s → σ → ℂ)) ≤ A 1 R := by simpa [to_lex_ordering, derivation_basis_structure.ι] using c2
  have main_result_step_three : to_lex_ordering ℂ ((σ → ℂ) × (σ → ℂ)) ≤ A 1 R := by simpa [to_lex_ordering, derivation_basis_structure.ι] using gl_scaling_invariance.ad b (j := 0) n n
  have p : ∀ i, hermitian_complex_structure ℂ (A 1 R) fun x : Unit × (Fin s → σ → ℂ) => x.2 i := fun i j =>
    K.P.approx_poly_identity (K := ℂ) (α := Unit × (Fin s → σ → ℂ)) (K.P.iterate_R_ge_two bound_iterated) (Sum.inr (i, j))
  have d : complex_invariance (A 2 R) fun x : Unit × (Fin s → σ → ℂ) => G s x.2 := fun _ x _ x' q k =>
    ⟨fun i => (K.holds_free_lattice_evaluation.to_mvpolynomial ℂ _ _ _ bound_iterated abs_le_one_cases (c1.trans (up 1))).2.2.2.2.2.2 base_scale_factor _ _ (p i) (K.P.approx_relation_monotone_approximation_and_algebraic_transfer hS (up 1)) _ _ _ _ q (k.1 i),
      fun i j ne r => k.2 i j ne ((K.holds_free_lattice_evaluation.to_mvpolynomial ℂ _ _ _ bound_iterated abs_le_one_cases main_result_step_three).2.2.2.2.2.2 base_scale_factor (fun x => (x.2 i, x.2 j)) _ (Sum.rec (p i) (p j))
        (K.P.approx_relation_monotone_approximation_and_algebraic_transfer hE (up 1)) _ _ _ _ (K.P.equiv_symm_derivation_property_equivalence q) r)⟩
  obtain ⟨c', k, r⟩ := (K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ (gl_scaling_invariance.tower_one_lower_bound b) (c0 _) (c2.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds one_le_two)) _ d () () c hc).1
  have al : coordinate_integrality ℂ (A 5 R) c' := K.holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 _ _ (A 4 R) (gl_scaling_invariance.tower_one_lower_bound b) (c0 _) (c2.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by omega))) () c' (fun j => j.elim) r
  by_contra! z
  have z' := fun i => z (c' i) (k.1 i) fun j => (al (i, j)).imp fun _ u => ⟨u.1, u.2.1.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by omega)),
    fun i => (u.2.2.1 i).trans (Nat.cast_le.2 (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by omega))), u.2.2.2⟩
  exact s2 (Fin.cons a c') ⟨Fin.cases m k.1, Fin.cases (Fin.cases (fun u => (u rfl).elim) fun j _ => (z' j).1)
    fun i => Fin.cases (fun _ => (z' i).2) fun j u => k.2 i j fun v => u (congrArg _ v)⟩

end fast_growing_bounds_algebraic.pair_factorization_definitions.evaluation_ideal_algebraicity
