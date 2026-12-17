import Mathlib
import Proofs.germ_transcendence_foundation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.germ_properties

open Filter Polynomial Set Topology

noncomputable section

theorem germ_element_has_sequence_representative {β : Type} (g : germ_abbrev β) : ∃ f : ℕ → β, (f : germ_abbrev β) = g :=
  Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩

theorem seq_zero_iff_eventually_zero_germ_properties {β : Type} [Zero β] (f : ℕ → β) :
    (f : germ_abbrev β) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := by
  show (f : germ_abbrev β) = ((0 : ℕ → β) : germ_abbrev β) ↔ _
  exact Filter.Germ.coe_eq

theorem ring_hom_map_seq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    germ_ring_hom_map f (g : germ_abbrev A) = ((fun m => f (g m) : ℕ → B) : germ_abbrev B) := rfl

theorem germ_injective_homomorphism_holds : ideal_geometry_conjectures.Z.germ_injective_hom_prop := ideal_geometry_conjectures.Z.germ_injective_hom_prop_holds

theorem germ_alg_closed : ideal_geometry_conjectures.Z.germ_alg_closed_prop := by
  intro C _ _
  refine IsAlgClosed.of_exists_root _ fun p h_nat_degree_bound_3 hirr => ?_
  have moller_character_formula : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  choose rep hrep using fun g : germ_abbrev C => germ_element_has_sequence_representative g
  let q : ℕ → C[X] := fun m =>
    X ^ p.natDegree + ∑ i : Fin p.natDegree, Polynomial.C (rep (p.coeff i) m) * X ^ (i : ℕ)
  have hq_bound : ∀ m, (q m).degree ≠ 0 := by
    intro m
    have h1 : (q m).degree = (p.natDegree : WithBot ℕ) := by
      simp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _),
        Polynomial.degree_X_pow]
    rw [h1]
    exact_mod_cast moller_character_formula.ne'
  choose r hr using fun m => IsAlgClosed.exists_root (q m) (hq_bound m)
  have h_sum_elim_eq : (r ^ p.natDegree + ∑ i : Fin p.natDegree, rep (p.coeff i) * r ^ (i : ℕ) : ℕ → C) = 0 := by
    funext m
    have := hr m
    simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
    simpa [Finset.sum_apply] using this
  have hg := congrArg (Filter.Germ.coeRingHom hyp) h_sum_elim_eq
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, Filter.Germ.coe_coeRingHom] at hg
  simp only [hrep] at hg
  refine ⟨(r : germ_abbrev C), ?_⟩
  conv_lhs => rw [h_nat_degree_bound_3.as_sum]
  rw [Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact hg

theorem germ_derivation_kernel : ideal_geometry_conjectures.Z.germ_derivation_kernel_prop := by
  intro C F _ _ _ D hD f hf
  obtain ⟨g, rfl⟩ := germ_element_has_sequence_representative f
  classical
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in hyp, D (g m) = 0 := by
    have : ((D ∘ g : ℕ → F) : germ_abbrev F) = 0 := by rw [← Filter.Germ.map_coe]; exact hf
    exact (seq_zero_iff_eventually_zero_germ_properties _).1 this
  refine ⟨((fun m => if h : D (g m) = 0 then Classical.choose (hD _ h) else 0 : ℕ → C) : germ_abbrev C), ?_⟩
  rw [ring_hom_map_seq]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with m hm
  simp only [dif_pos hm]
  exact Classical.choose_spec (hD _ hm)

theorem germ_derivation_lift : ideal_geometry_conjectures.Z.germ_derivation_lift_prop := by
  intro C F _ _ _ D
  letI : Algebra (germ_abbrev C) (germ_abbrev F) := (germ_ring_hom_map (algebraMap C F)).toAlgebra
  refine ⟨{ toFun := Filter.Germ.map D
            map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
              congrArg Filter.Germ.ofFun (funext fun m => D.map_add (u m) (v m))
            map_smul' := fun c u => Filter.Germ.inductionOn₂ c u fun c u =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (algebraMap C F (c m) * u m) = c m • D (u m)
                rw [Algebra.smul_def, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul])
            map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D.map_one_eq_zero)
            leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun a b =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (a m * b m) = a m * D (b m) + b m * D (a m)
                rw [D.leibniz, smul_eq_mul, smul_eq_mul]) }, fun f => rfl⟩

theorem mvpolynomial_monomial_sum_eq_zero_iff {R σ : Type} [CommSemiring R] (S : Finset (σ →₀ ℕ))
    (a : (σ →₀ ℕ) → R) :
    (∑ s ∈ S, MvPolynomial.monomial s (a s)) = 0 ↔ ∀ s ∈ S, a s = 0 := by
  classical
  constructor
  · intro h s hs
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff s) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hs] using this
  · intro h
    exact Finset.sum_eq_zero fun s hs => by rw [h s hs, map_zero]

theorem eval2_seq_commutes {C F σ : Type} [Field C] [Field F] [Algebra C F] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F) :
    MvPolynomial.eval₂ (germ_ring_hom_map (algebraMap C F)) (fun i => (Filter.Germ.ofFun (fun m => y m i) : germ_abbrev F))
      (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : germ_abbrev C)) =
    Filter.Germ.ofFun (fun m =>
      MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m))) := by
  have h_sum_elim_eq : (fun m => MvPolynomial.eval₂ (algebraMap C F) (y m)
      (∑ s ∈ S, MvPolynomial.monomial s (c s m))) =
      ∑ s ∈ S, (fun m => algebraMap C F (c s m)) * s.prod (fun n e => (fun m => y m n) ^ e) := by
    funext m
    simp [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.sum_apply, Finsupp.prod,
      Finset.prod_apply]
  rw [h_sum_elim_eq]
  show _ = Filter.Germ.coeRingHom hyp _
  simp only [map_sum, map_mul, map_finsuppProd, map_pow, Filter.Germ.coe_coeRingHom,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, ring_hom_map_seq]

theorem germ_polynomial_eventually_nonzero : ideal_geometry_conjectures.Z.germ_polynomial_eventually_nonzero_prop := by
  intro C F _ _ _ σ _ S c y
  constructor
  · rw [Ne, mvpolynomial_monomial_sum_eq_zero_iff]
    simp only [seq_zero_iff_eventually_zero_germ_properties]
    rw [← Filter.eventually_all_finset, ← (Filter.hyperfilter ℕ).eventually_not]
    simp only [Ne, mvpolynomial_monomial_sum_eq_zero_iff]
  · rw [eval2_seq_commutes, seq_zero_iff_eventually_zero_germ_properties]

theorem finite_type_eventually_constant : ideal_geometry_conjectures.Z.finite_type_eventually_constant_prop := by
  intro β _ f
  by_contra h
  have h1 := not_exists.1 h
  have h2 : ∀ b : β, ∀ᶠ m in hyp, f m ≠ b := fun b => (Filter.hyperfilter ℕ).eventually_not.2 (h1 b)
  have h3 : ∀ᶠ m in hyp, ∀ b : β, f m ≠ b := Filter.eventually_all.2 h2
  obtain ⟨m, hm⟩ := h3.exists
  exact hm (f m) rfl

theorem mem_analytic_on_unit_interval_iff {f : unit_interval → ℂ} :
    f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : unit_interval, f t = F t := Iff.rfl

def unit_factor_two : unit_interval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem nonzero_analytic_iff_nonvanishing (f : matrix_entrywise_analytic_complex_structure_analytic_matrices) : f ≠ 0 ↔ ∃ t : unit_interval, (f : unit_interval → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem analytic_nonvanishing_eventually {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, chi_in_weighted_set⟩ := h
    exact chi_in_weighted_set (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem nonzero_analytic_has_nonvanishing_point {f : matrix_entrywise_analytic_complex_structure_analytic_matrices} (hf : f ≠ 0) {F : ℝ → ℂ} (in_tsch_eval : ∀ t : unit_interval, (f : unit_interval → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (nonzero_analytic_iff_nonvanishing f).1 hf
  exact ⟨t, t.2, by rwa [← in_tsch_eval]⟩

theorem analytic_subring_integral_domain : ideal_geometry_conjectures.Z.is_integral_domain_germ_foundation := by
  letI : Nontrivial matrix_entrywise_analytic_complex_structure_analytic_matrices := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) unit_factor_two) h
      simp at this⟩⟩
  letI : NoZeroDivisors matrix_entrywise_analytic_complex_structure_analytic_matrices := ⟨fun {f g} hfg => by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      obtain ⟨F, hF, in_tsch_eval⟩ := mem_analytic_on_unit_interval_iff.1 f.2
      obtain ⟨G, hG, h_g_dominates⟩ := mem_analytic_on_unit_interval_iff.1 g.2
      have e1 := analytic_nonvanishing_eventually hF (nonzero_analytic_has_nonvanishing_point kernel_nonzero.1 in_tsch_eval) unit_factor_two.2
      have e2 := analytic_nonvanishing_eventually hG (nonzero_analytic_has_nonvanishing_point kernel_nonzero.2 h_g_dominates) unit_factor_two.2
      have g_inverse_lipschitz : ∀ᶠ z in 𝓝[≠] (unit_factor_two : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds unit_factor_two.2)
      obtain ⟨z, coordinate_satisfies_H, hz2, hz3⟩ := (e1.and (e2.and g_inverse_lipschitz)).exists
      have := congrArg (fun h : matrix_entrywise_analytic_complex_structure_analytic_matrices => (h : unit_interval → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, in_tsch_eval, h_g_dominates, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [coordinate_satisfies_H h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem analytic_subring_zero_sets_countable : ideal_geometry_conjectures.Z.zero_sets_countable := by
  intro f hf kernel_nonzero
  obtain ⟨F, hF, in_tsch_eval⟩ := mem_analytic_on_unit_interval_iff.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (funext fun t => by rw [in_tsch_eval]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have one_point_weighted_sum_probabilistic_independence_bounds : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (analytic_nonvanishing_eventually hF hF' hx.1).mono fun z hz h_z_eq => hz h_z_eq.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← in_tsch_eval]; exact ht⟩

theorem nonconstant_implies_transcendental_instance : ideal_geometry_conjectures.Z.nonconstant_implies_transcendental := by
  haveI : IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices := analytic_subring_integral_domain
  rintro f ⟨s, t, hst⟩ ⟨p, hp0, hpf⟩
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots] at hpf
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, Polynomial.aeval_X] at hpf
  rcases mul_eq_zero.1 hpf with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 ((map_eq_zero_iff _ (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices).injective).1 h))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have bilinear_form_add_left_pointwise_product_bilinear_shift : f = algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices a := sub_eq_zero.1 ha
    apply hst
    rw [bilinear_form_add_left_pointwise_product_bilinear_shift]
    simp

section fraction_ring_embedding

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def derivation_logarithmic_derivative_germ_properties (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem algebraMap_nonzero_of_ne_zero {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem derivation_log_deriv_well_defined (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    derivation_logarithmic_derivative_germ_properties K d a b = derivation_logarithmic_derivative_germ_properties K d a' b' := by
  have hB := algebraMap_nonzero_of_ne_zero (K := K) hb
  have hB' := algebraMap_nonzero_of_ne_zero (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold derivation_logarithmic_derivative_germ_properties
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def extend_derivation_to_fraction_ring (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  derivation_logarithmic_derivative_germ_properties K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem extend_derivation_quotient_rule (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : extend_derivation_to_fraction_ring K d u = derivation_logarithmic_derivative_germ_properties K d a b :=
  derivation_log_deriv_well_defined d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem derivation_extension_exists_germ_properties (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = derivation_logarithmic_derivative_germ_properties K d a b := by
  refine ⟨{ toFun := extend_derivation_to_fraction_ring K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => extend_derivation_quotient_rule d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, boolean_component_weight⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebraMap_nonzero_of_ne_zero (K := K) hb
    have hB' := algebraMap_nonzero_of_ne_zero (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← boolean_component_weight]; ring
    show extend_derivation_to_fraction_ring K d (u + v) = extend_derivation_to_fraction_ring K d u + extend_derivation_to_fraction_ring K d v
    rw [extend_derivation_quotient_rule d (mul_ne_zero hb hb') huv, extend_derivation_quotient_rule d hb hu, extend_derivation_quotient_rule d hb' boolean_component_weight]
    unfold derivation_logarithmic_derivative_germ_properties
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := algebraMap_nonzero_of_ne_zero (K := K) hb
    have h_reduce_2 : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show extend_derivation_to_fraction_ring K d (r • u) = (RingHom.id R r) • extend_derivation_to_fraction_ring K d u
    rw [extend_derivation_quotient_rule d hb h_reduce_2, extend_derivation_quotient_rule d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold derivation_logarithmic_derivative_germ_properties
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show extend_derivation_to_fraction_ring K d 1 = 0
    rw [extend_derivation_quotient_rule d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [derivation_logarithmic_derivative_germ_properties]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, boolean_component_weight⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebraMap_nonzero_of_ne_zero (K := K) hb
    have hB' := algebraMap_nonzero_of_ne_zero (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← boolean_component_weight]; ring
    show extend_derivation_to_fraction_ring K d (u * v) = u • extend_derivation_to_fraction_ring K d v + v • extend_derivation_to_fraction_ring K d u
    rw [extend_derivation_quotient_rule d (mul_ne_zero hb hb') huv, extend_derivation_quotient_rule d hb hu, extend_derivation_quotient_rule d hb' boolean_component_weight,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' boolean_component_weight]
    unfold derivation_logarithmic_derivative_germ_properties
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show extend_derivation_to_fraction_ring K d _ = _
    rw [extend_derivation_quotient_rule d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [derivation_logarithmic_derivative_germ_properties]

end fraction_ring_embedding

theorem derivative_local_agreement {f : unit_interval → ℂ} {F : ℝ → ℂ} (in_tsch_eval : ∀ t : unit_interval, f t = F t) (t : unit_interval) :
    extend_by_zero_germ_foundation f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [extend_by_zero_germ_foundation, dif_pos hx]
  exact in_tsch_eval ⟨x, hx⟩

theorem eq_deriv_of_extension {f : unit_interval → ℂ} {F : ℝ → ℂ} (in_tsch_eval : ∀ t : unit_interval, f t = F t) (t : unit_interval) :
    dot_product_eval f t = deriv F t := (derivative_local_agreement in_tsch_eval t).deriv_eq

theorem derivative_preserves_class {f : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) : dot_product_eval f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := by
  obtain ⟨F, hF, in_tsch_eval⟩ := mem_analytic_on_unit_interval_iff.1 hf
  exact mem_analytic_on_unit_interval_iff.2 ⟨deriv F, hF.deriv, eq_deriv_of_extension in_tsch_eval⟩

def deriv_analytic : Derivation ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices matrix_entrywise_analytic_complex_structure_analytic_matrices where
  toFun f := ⟨dot_product_eval f, derivative_preserves_class f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, in_tsch_eval⟩ := mem_analytic_on_unit_interval_iff.1 f.2
    obtain ⟨G, hG, h_g_dominates⟩ := mem_analytic_on_unit_interval_iff.1 g.2
    have hfg : ∀ t : unit_interval, ((f + g : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = (F + G) t := fun t => by simp [in_tsch_eval, h_g_dominates]
    apply Subtype.ext
    funext t
    show dot_product_eval ((f + g : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = dot_product_eval f t + dot_product_eval g t
    rw [eq_deriv_of_extension hfg, eq_deriv_of_extension in_tsch_eval, eq_deriv_of_extension h_g_dominates,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, in_tsch_eval⟩ := mem_analytic_on_unit_interval_iff.1 f.2
    have hcf : ∀ t : unit_interval, ((c • f : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [in_tsch_eval]
    apply Subtype.ext
    funext t
    show dot_product_eval ((c • f : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = c * dot_product_eval f t
    rw [eq_deriv_of_extension (F := fun x => c * F x) hcf, eq_deriv_of_extension in_tsch_eval, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : unit_interval, ((1 : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show dot_product_eval ((1 : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = 0
    rw [eq_deriv_of_extension (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, in_tsch_eval⟩ := mem_analytic_on_unit_interval_iff.1 f.2
    obtain ⟨G, hG, h_g_dominates⟩ := mem_analytic_on_unit_interval_iff.1 g.2
    have hfg : ∀ t : unit_interval, ((f * g : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = (F * G) t := fun t => by simp [in_tsch_eval, h_g_dominates]
    apply Subtype.ext
    funext t
    show dot_product_eval ((f * g : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) t = (f : unit_interval → ℂ) t * dot_product_eval g t + (g : unit_interval → ℂ) t * dot_product_eval f t
    rw [eq_deriv_of_extension hfg, eq_deriv_of_extension in_tsch_eval, eq_deriv_of_extension h_g_dominates,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, in_tsch_eval, h_g_dominates]
    ring

theorem derivation_coercion_eq_derivative (f : matrix_entrywise_analytic_complex_structure_analytic_matrices) : ((deriv_analytic f : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) = dot_product_eval f := rfl

theorem analytic_proportionality_on_interval {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (h_min_spec : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, height_of_finite_family_nonneg, h_finite_family_nonneg⟩ := h_min_spec
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds height_of_finite_family_nonneg).and ((hG t0 height_of_finite_family_nonneg).continuousAt.eventually_ne h_finite_family_nonneg)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 homogeneous_form_eval_diophantine_approximation_main_2
  have heq : EqOn (F / G) (fun _ => F t0 / G t0) (Metric.ball t0 ε) := by
    apply IsOpen.eqOn_of_deriv_eq Metric.isOpen_ball (convex_ball t0 ε).isPreconnected
    · intro t ht
      exact ((hF t (hball t ht).1).differentiableAt.div (hG t (hball t ht).1).differentiableAt
        (hball t ht).2).differentiableWithinAt
    · exact differentiableOn_const _
    · intro t ht
      obtain ⟨h1, h2⟩ := hball t ht
      have hd := ((hF t h1).differentiableAt.hasDerivAt).div ((hG t h1).differentiableAt.hasDerivAt) h2
      rw [hd.deriv, deriv_const, hW t h1, sub_self, zero_div]
    · exact Metric.mem_ball_self hε
    · rfl
  have hH : AnalyticOnNhd ℝ (fun t => F t - F t0 / G t0 * G t) (Ioo 0 1) :=
    hF.sub (analyticOnNhd_const.mul hG)
  have hz : (fun t => F t - F t0 / G t0 * G t) =ᶠ[𝓝 t0] 0 := by
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have h1 := heq ht
    have h2 := (hball t ht).2
    simp only [Pi.div_apply] at h1
    rw [div_eq_iff h2] at h1
    simp [← h1]
  refine ⟨F t0 / G t0, fun t ht => ?_⟩
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo height_of_finite_family_nonneg hz ht
  simpa [sub_eq_zero] using this

theorem derivation_closure_property_instance : ideal_geometry_conjectures.Z.derivation_closure_property_germ_foundation := by
  intro inst
  obtain ⟨D, hD1, local_cont_diff_congruence⟩ := derivation_extension_exists_germ_properties (R := ℂ) (A := matrix_entrywise_analytic_complex_structure_analytic_matrices) (K := FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) deriv_analytic
  refine ⟨D, fun f => ⟨deriv_analytic f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors matrix_entrywise_analytic_complex_structure_analytic_matrices) u
  have hb : (b : matrix_entrywise_analytic_complex_structure_analytic_matrices) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := algebraMap_nonzero_of_ne_zero (K := FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) hb
  rw [local_cont_diff_congruence u a b hb hab] at hu
  have hw : deriv_analytic a * (b : matrix_entrywise_analytic_complex_structure_analytic_matrices) = a * deriv_analytic b := by
    unfold derivation_logarithmic_derivative_germ_properties at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', h_succ_le_pow_two⟩ := mem_analytic_on_unit_interval_iff.1 a.2
  obtain ⟨B', hB', h_bounded_height_3n⟩ := mem_analytic_on_unit_interval_iff.1 (b : matrix_entrywise_analytic_complex_structure_analytic_matrices).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : matrix_entrywise_analytic_complex_structure_analytic_matrices => (g : unit_interval → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, derivation_coercion_eq_derivative] at this
    rwa [eq_deriv_of_extension h_succ_le_pow_two, eq_deriv_of_extension h_bounded_height_3n, h_succ_le_pow_two, h_bounded_height_3n] at this
  obtain ⟨c, hc⟩ := analytic_proportionality_on_interval hA' hB' (nonzero_analytic_has_nonvanishing_point hb h_bounded_height_3n) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c * (b : matrix_entrywise_analytic_complex_structure_analytic_matrices) := by
    apply Subtype.ext
    funext t
    simp [h_succ_le_pow_two, h_bounded_height_3n, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end ideal_geometry_conjectures.Z.germ_properties
