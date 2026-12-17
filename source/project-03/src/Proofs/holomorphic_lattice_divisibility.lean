import Proofs.scheme_morphism_evaluation
import Proofs.local_to_global_loc
import Proofs.local_division_theta

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
section
open kz_exponential_property vanishing_ideal_cone_geometry.field_extension_with_base_equiv
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : kz_exponential_property.schematization_data (σ := i) t u)
include hu

theorem limit_top_le_preimage_opens {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).additive_spec_hom_left_component ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).additive_spec_hom_left_component ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).additive_spec_hom_left_component ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, period_matrix_col0, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).additive_spec_hom_left_component default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.gaussians_is_gaussian W 0).1 x (instance_size_le_iff.2 period_matrix_col0)
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v boolean_component_weight c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, instance_size_le_iff.1 c⟩ (instance_size_le_iff.1 (hε boolean_component_weight))
    refine (basicOpen_preimage_iff_ev_ne_zero (hε boolean_component_weight) s).1 (instance_size_le_iff.2 s2) ((analytic_continuation_bounds.differentiable_implies_analytic_analytic_continuation_bounds Metric.isOpen_ball
      ((hu.gaussians_is_gaussian W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected parameter_y_at_least_one ?_ boolean_component_weight)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds parameter_y_at_least_one] with w a b
    exact by_contra fun e => a fun q hq => s1 ((basicOpen_preimage_iff_ev_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := alg_closed_surjectivity_vanishing_ideal_cone_geometry i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (instance_size_le_iff.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem local_factorization_holomorphic_b_p (k : Fin g) (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ),
    IsOpen V ∧ x ∈ V ∧ DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧
    (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ U ∧ p z = b z * kz_exponential_property.ev (u z).additive_spec_hom_left_component U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, period_matrix_col0, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).additive_spec_hom_left_component default) trivial
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, period_matrix_col0⟩ ⟨_, instance_size_le_iff.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, pm_identity⟩ q_bracket_bound
  have := hW.isLocalization_basicOpen s
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj s (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.gaussians_is_gaussian W 0).1
  refine ⟨_, fun z => kz_exponential_property.ev (u z).additive_spec_hom_left_component W s ^ (n + 1), fun z => kz_exponential_property.ev (u z).additive_spec_hom_left_component W p *
    kz_exponential_property.ev (u z).additive_spec_hom_left_component W s, o, instance_size_le_iff.2 period_matrix_col0, (hu.gaussians_is_gaussian W s).2.pow _,
    (hu.gaussians_is_gaussian W _).2.mul (hu.gaussians_is_gaussian W s).2, fun z hz =>
      (limit_top_le_preimage_opens hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((basicOpen_preimage_iff_ev_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (basicOpen_preimage_iff_ev_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), ?_⟩
  have := congrArg (scheme_morphism_to_affine_chart _ h1) hp
  rw [map_mul, map_pow, ← ev_eq_section_hom, ← ev_eq_section_hom, ← ev_eq_section_hom, ev_restrict_compatible s1 h1] at this
  erw [ev_restrict_compatible (B.X.left.basicOpen_le s) h1, ev_restrict_compatible (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this]
  ring

end

def divisibility_condition_def_theta_function_analytic_lattice (A : Set (Fin g → ℂ)) (τ : (Fin g → ℂ) → ℂ) (W : Set (Fin g → ℂ))
    (q : (Fin g → ℂ) → Fin 2 → ℂ) : Prop :=
  IsOpen W ∧ DifferentiableOn ℂ q W ∧ (∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0) ∧
    (∀ z ∈ W, z ∈ A → q z 1 = τ z * q z 0) ∧ ∀ W₂ ⊆ W, IsOpen W₂ →
      ∀ a : (Fin g → ℂ) → Fin 2 → ℂ, DifferentiableOn ℂ a W₂ →
        (∀ z ∈ W₂, z ∈ A → a z 1 = τ z * a z 0) →
          ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z • q z

theorem identity_principle_holomorphic {W : Set (Fin g → ℂ)} (hW : IsOpen W) {F G b : (Fin g → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F W) (hG : DifferentiableOn ℂ G W) (hb : ∀ z ∈ W, ∃ᶠ y in 𝓝 z, b y ≠ 0)
    (h : ∀ z ∈ W, b z ≠ 0 → F z = G z) : ∀ z ∈ W, F z = G z := fun z hz =>
  tendsto_nhds_unique_of_frequently_eq (hF.continuousOn.continuousAt (hW.mem_nhds hz))
    (hG.continuousOn.continuousAt (hW.mem_nhds hz))
    (((hb z hz).and_eventually (hW.mem_nhds hz)).mono fun y hy => h y hy.2 hy.1)

theorem lattice_divisibility_from_local_data {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (hp : ∀ l ∈ Λ, ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z)
    (hl : ∀ x, ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ), IsOpen V ∧ x ∈ V ∧
      DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
      ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z * τ z) : theta_character_structure Λ (divisibility_condition_def_theta_function_analytic_lattice A τ) := by
  refine ⟨fun x => ?_, fun W q h => ⟨h.1, h.2.1, h.2.2.1⟩, fun W q W' q' h h' =>
    h.2.2.2.2 _ Set.inter_subset_left (h.1.inter h'.1) q' (h'.2.1.mono Set.inter_subset_right)
      fun z hz => h'.2.2.2.1 z hz.2, fun l hl W q ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨V, b, p, v1, v2, exponential_size_bound, p1, product_le_exponential, card_le_two_pow_threshold⟩ := hl x
    obtain ⟨W, q, p', period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := local_division_factorization_theta_function_analytic_lattice v1 v2 p1 exponential_size_bound (product_le_exponential x v2)
    have key : ∀ z ∈ W, b z ≠ 0 → p' z = τ z * q z := fun z hz h =>
      mul_right_cancel₀ h (by rw [← ev_negation_identity z hz, (card_le_two_pow_threshold z (weight_vector_root_height_bounds_3_3 hz) h).2]; ring)
    obtain ⟨c₀, -, c2⟩ := four_arg_typed_product W subset_rfl period_matrix_col0 b p (exponential_size_bound.mono weight_vector_root_height_bounds_3_3) (p1.mono weight_vector_root_height_bounds_3_3) fun _ _ => rfl
    refine ⟨W, fun z => ![q z, p' z], between_points_inequality, period_matrix_col0, differentiableOn_pi.2 fun i => by
      fin_cases i; exacts [q_bracket_bound, pm_identity], fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · refine ((product_le_exponential z (weight_vector_root_height_bounds_3_3 hz)).and_eventually (period_matrix_col0.mem_nhds hz)).mono fun y hy e => hy.1 ?_
      rw [c2 y hy.2, show q y = 0 from congrFun e 0, mul_zero]
    · exact identity_principle_holomorphic (period_matrix_col0.inter hA) (pm_identity.mono Set.inter_subset_left) ((hτ.mono Set.inter_subset_right).mul
        (q_bracket_bound.mono Set.inter_subset_left)) (fun z hz => product_le_exponential z (weight_vector_root_height_bounds_3_3 hz.1)) (fun z hz => key z hz.1) z
        ⟨hz, hz'⟩
    · have a0 := differentiableOn_pi.1 a1
      have s' := s.trans weight_vector_root_height_bounds_3_3
      obtain ⟨c, c1, c2⟩ := four_arg_typed_product W₂ s o (a · 0) (a · 1) (a0 0) (a0 1)
        (identity_principle_holomorphic o ((p1.mono s').mul (a0 0)) ((a0 1).mul (exponential_size_bound.mono s')) (fun z hz => product_le_exponential z (s' hz))
          fun z hz h => by
            rw [a2 z hz (card_le_two_pow_threshold z (s' hz) h).1, (card_le_two_pow_threshold z (s' hz) h).2]
            ring)
      refine ⟨c, c1, fun z hz => funext fun i => ?_⟩
      fin_cases i
      · exact c2 z hz
      · exact identity_principle_holomorphic o (a0 1) (c1.mul (pm_identity.mono s)) (fun z hz => product_le_exponential z (s' hz)) (fun z hz h => by
          rw [a2 z hz (card_le_two_pow_threshold z (s' hz) h).1, Pi.mul_apply, key z (s hz) h, c2 z hz]
          ring) z hz
  · have d : ∀ l : Fin g → ℂ, Differentiable ℂ (· + l) := fun l => by fun_prop
    refine ⟨h1.preimage (d l).continuous, h2.comp (d l).differentiableOn fun _ h => h,
      fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · have := h3 _ hz
      rwa [← map_add_right_nhds, frequently_map] at this
    · exact (h4 (z + l) hz ((hp l hl z).1.2 hz')).trans (by rw [(hp l hl z).2])
    · obtain ⟨c, c1, c2⟩ := h5 ((· + -l) ⁻¹' W₂) (fun z hz => by simpa using s hz)
        (o.preimage (d _).continuous) (fun z => a (z + -l))
        (a1.comp (d _).differentiableOn fun _ h => h) fun z hz hz' => by
          rw [a2 _ hz ((hp _ (neg_mem hl) z).1.2 hz'), (hp _ (neg_mem hl) z).2]
      exact ⟨fun z => c (z + l), c1.comp (d l).differentiableOn fun z hz => by simpa using hz,
        fun z hz => by simpa using c2 (z + l) (by simpa using hz)⟩

theorem existence_positive_semidefinite_matrix {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (h₀ : 0 ∈ A) (h : theta_character_structure Λ (divisibility_condition_def_theta_function_analytic_lattice A τ)) (k : is_lattice Λ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosSemidef ∧
      (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitian_form_bilinear H l l').im = n) ∧ ∀ v ∈ A, H *ᵥ v = 0 → τ v = τ 0 := by
  obtain ⟨H, ϑ, h1, h2⟩ := h.scaled_width_nnreal k
  have e : ∀ z ∈ A, ϑ z 1 = τ z * ϑ z 0 := fun z hz => by
    obtain ⟨W, q, w, r⟩ := h.ex z
    obtain ⟨c, -, hc⟩ := h2 W q r z w
    simp only [hc, Pi.smul_apply, smul_eq_mul, r.2.2.2.1 z w hz]
    ring
  have f : ∃ᶠ y in 𝓝 0, ϑ y ≠ 0 := by
    obtain ⟨W, q, w, r⟩ := h.ex 0
    refine ((r.2.2.1 0 w).and_eventually (r.1.mem_nhds w)).mono fun y hy => ?_
    obtain ⟨c, c0, hc⟩ := h2 W q r y hy.2
    rw [hc]
    exact smul_ne_zero c0 hy.1
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := h1.to_nat_primrec k fun c => by simp [c] at f
  refine ⟨H, p1, p2, fun v boolean_component_weight h0 => ?_⟩
  have c : ContinuousAt (· + v) (0 : Fin g → ℂ) := by fun_prop
  have m : A ∈ 𝓝 (0 + v) := hA.mem_nhds (by rwa [zero_add])
  have := tendsto_nhds_unique_of_frequently_eq
    (ContinuousAt.comp (f := (· + v)) (hτ.continuousOn.continuousAt m) c)
    (hτ.continuousOn.continuousAt (hA.mem_nhds h₀))
    (((f.and_eventually (hA.mem_nhds h₀)).and_eventually (c m)).mono fun y ⟨⟨parameter_y_at_least_one, y2⟩, h_zero_set_cover⟩ => by
      have a := e _ h_zero_set_cover
      rw [two_pow_le_ack_three v h0, e y y2] at a
      refine (mul_right_cancel₀ (fun z => parameter_y_at_least_one (funext fun i => ?_)) a).symm
      fin_cases i
      · exact z
      · exact (e y y2).trans (by rw [z, mul_zero]; rfl))
  simpa using this

theorem degree_plus_one_le_val_plus_bound {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : kz_exponential_property.schematization_data (σ := i) t u) (k : is_lattice u.ker) : ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧
      ∀ l ∈ u.ker, ∀ l' ∈ u.ker, ∃ n : ℤ, (hermitian_form_bilinear H l l').im = n := by
  classical
  have o := (hu.gaussians_is_gaussian U 0).1
  choose H h1 h2 h3 using fun a : Fin g => existence_positive_semidefinite_matrix o (hu.gaussians_is_gaussian U (t a)).2 hu.mem
    (lattice_divisibility_from_local_data (Λ := u.ker) o (hu.gaussians_is_gaussian U (t a)).2 (fun l hl z => by
      have : u (z + l) = u z := by rw [map_add, show u l = 0 from hl, add_zero]
      simp only [Set.mem_ofPred_eq, this, and_self]) (local_factorization_holomorphic_b_p hu a)) k
  have substitution_hom : (∑ a, H a).PosSemidef := posSemidef_sum _ fun a _ => h1 a
  refine ⟨∑ a, H a, posDef_iff_dotProduct_mulVec.2 ⟨substitution_hom.isHermitian, fun v boolean_component_weight =>
    (substitution_hom.dotProduct_mulVec_nonneg v).lt_of_ne' fun c => boolean_component_weight ?_⟩, fun l hl l' hl' => ?_⟩
  · rw [sum_mulVec, dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => (h1 a).dotProduct_mulVec_nonneg v] at c
    have d : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have d1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.deriv d (zero_smul _ _).symm
    have m : ∀ᶠ s : ℂ in 𝓝 0, s • v ∈ {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ U} :=
      d.continuousAt (o.mem_nhds (by rw [zero_smul]; exact hu.mem))
    exact d1.unique ((hasDerivAt_const (0 : ℂ) fun a => kz_exponential_property.ev (u 0).additive_spec_hom_left_component U (t a)).congr_of_eventuallyEq
      (m.mono fun s hs => funext fun a => h3 a _ hs (by
        rw [mulVec_smul, (h1 a).dotProduct_mulVec_zero_iff.1 (c a (Finset.mem_univ a)),
          smul_zero])))
  · choose n hn using fun a => h2 a l hl l' hl'
    refine ⟨∑ a, n a, ?_⟩
    simp only [hermitian_form_bilinear] at hn ⊢
    rw [sum_mulVec, dotProduct_sum, Complex.im_sum]
    simp [hn]

end group_action_lifting.T
