import Mathlib
import Proofs.transcendence_approximation
import Proofs.intermediate_field_ideal
import Proofs.specialization_coordinate_relation
import Proofs.complex_transcendence_extension
import Proofs.transcendence_degree_bound_3
import Proofs.sl2_matrix_divisibility
import Proofs.transcendence_degree_2
import Proofs.germ_transcendence_degree
import Proofs.alg_indep_transcendence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.C

open abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness MvPolynomial
open roth_type_height_bounds (specialized_dimension)

noncomputable section

theorem countable_intermediate_field_containing_finite_set (S : Finset ℂ) : ∃ var_index_eq : IntermediateField ℚ ℂ, Countable var_index_eq ∧
    (∀ z : ℂ, IsAlgebraic var_index_eq z → z ∈ var_index_eq) ∧ ∀ c ∈ S, c ∈ var_index_eq := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem algebraic_closure_le_intermediate {var_index_eq : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic var_index_eq z → z ∈ var_index_eq) :
    algebraicClosure ℚ ℂ ≤ var_index_eq := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem finite_generators_for_radical_ideal {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : coeff_bounded_radical_ideal Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, fg_span_witness, h_deformation⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(fg_span_witness hb).1, (fg_span_witness hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, h_deformation]

theorem coefficients_in_subfield_implies_map_range {n : ℕ} {var_index_eq : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ var_index_eq) : g ∈ Set.range (MvPolynomial.map (algebraMap var_index_eq ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem total_degree_preserved_under_map_transcendence_degree_bounds_3 {n : ℕ} {var_index_eq : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) var_index_eq) :
    (MvPolynomial.map (algebraMap var_index_eq ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap var_index_eq ℂ))]

theorem map_mvpolynomial_vars_preserved {n : ℕ} {var_index_eq : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) var_index_eq) :
    (MvPolynomial.map (algebraMap var_index_eq ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap var_index_eq ℂ))

theorem algebraically_independent_card_le_transcendence_degree {n : ℕ} {var_index_eq : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent var_index_eq (fun i : S => ξ i)) : S.card ≤ specialized_dimension var_index_eq ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ ideal_geometry_conjectures.rank_in_subset var_index_eq (Set.range ξ) := by
    unfold ideal_geometry_conjectures.rank_in_subset
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid var_index_eq ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← roth_type_height_bounds.matrix_bound_from_data.transcendence_degree_eq_range] at h1
  exact_mod_cast h1

theorem is_algebraic_extension_of_subfield {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem is_algebraic_adjoin_transitivity {var_index_eq : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin var_index_eq A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin var_index_eq B) b) :
    IsAlgebraic (IntermediateField.adjoin var_index_eq B) a := by
  rw [← ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.matroid_closure_eq_algebraic_closure] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid var_index_eq ℂ).closure B := fun b hb =>
    (ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.matroid_closure_eq_algebraic_closure B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid var_index_eq ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem zero_transcendence_degree_implies_algebraic {n : ℕ} {var_index_eq : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : specialized_dimension var_index_eq x = 0) (i : Fin n) :
    IsAlgebraic var_index_eq (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent var_index_eq (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental var_index_eq (x i) from hi)
  have h2 := algebraically_independent_card_le_transcendence_degree h1
  simp [h] at h2

theorem algebraic_over_adjoin_from_relation {n : ℕ} {var_index_eq : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ var_index_eq) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : j_related_by_hecke N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin var_index_eq (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := ideal_geometry_conjectures.Z.complex_endomorphism_extension.hecke_relation_implies_algebraicity_instance N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin var_index_eq (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {x a} →+* IntermediateField.adjoin var_index_eq (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact is_algebraic_extension_of_subfield φ (fun _ => rfl) h1

theorem exists_maximal_independent_subset {n : ℕ} (var_index_eq : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin var_index_eq (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent var_index_eq (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin var_index_eq (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = specialized_dimension var_index_eq x := by
  classical
  obtain ⟨I', last_obtained, indep_subset_x, transcendence_degree_2⟩ := roth_type_height_bounds.matrix_bound_from_data.exists_max_algebraically_independent_subset_transcendence_degree_fundamentals var_index_eq ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have h_image_eq_range : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have h_image_range : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := indep_subset_x.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [h_image_eq_range]
    refine is_algebraic_adjoin_transitivity (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact transcendence_degree_2 ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, last_obtained]
    apply le_antisymm
    · exact weierstrass_height_lattice.germ_transcendence_degree.adjoin_transcendence_degree_monotone _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin var_index_eq (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact weierstrass_height_lattice.germ_transcendence_degree.adjoin_transcendence_degree_monotone _ _ fun i => by rw [← h_image_range]; exact h i

theorem exists_disjoint_independent_complement {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ j_related_by_hecke N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, j_related_by_hecke N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ j_related_by_hecke N (ξ i) (ξ a))
  have h_bound_54 : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, h_maximal_indep⟩ := Finset.exists_max_image U Finset.card ⟨∅, h_bound_54⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨h_intro_25, h_pair_10⟩ := hSU
  refine ⟨S, ?_, h_pair_10, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi h_not_mem
    have := h_intro_25 hi
    simp at this
    exact this h_not_mem
  · intro i h_not_mem hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using h_not_mem) h_intro_25, ?_⟩
      intro u hu v ratio_le_sum_cross huv N hN
      rw [Finset.mem_insert] at hu ratio_le_sum_cross
      rcases hu with rfl | hu <;> rcases ratio_le_sum_cross with rfl | ratio_le_sum_cross
      · exact huv rfl
      · exact hno v ratio_le_sum_cross N (abc_analytic_foundation.J.smith_normal_form_main_result_e N _ _ hN)
      · exact hno u hu N hN
      · exact h_pair_10 u hu v ratio_le_sum_cross huv N hN
    have := h_maximal_indep _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem kernel_membership_of_eval {n : ℕ} (var_index_eq : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ complex_affine_variety (Ideal.map (MvPolynomial.map (algebraMap var_index_eq ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) var_index_eq →ₐ[var_index_eq] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap var_index_eq ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) var_index_eq →ₐ[var_index_eq] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem opaque_composite_theorem_under_three_hypotheses (hB : transfer_to_algebraically_closed_field) (sep_implies_finite : separation_implies_finiteness) (pairwise_poly_relation : pairwise_relation_polynomial) : main_statement_univ := by
  intro n δ p q hδ h_k_g_snd h_alg_independent_7
  classical
  obtain ⟨hq, hpq, exists_orthogonal_nilpotent_element⟩ := h_alg_independent_7
  obtain ⟨log2_color_count, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, h_finite_generators⟩ := finite_generators_for_radical_ideal h_k_g_snd
  let const_nat_is_pred : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ complex_affine_variety q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ complex_affine_variety q, y i = c) → ∀ y ∈ complex_affine_variety q, y i = const_nat_is_pred i := by
    intro i h y hy
    simp only [const_nat_is_pred, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨var_index_eq, h_countable_field, field_contains_finite, max_image_witness⟩ := countable_intermediate_field_containing_finite_set
    (log2_color_count.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image const_nat_is_pred)
  have hQb : algebraicClosure ℚ ℂ ≤ var_index_eq := algebraic_closure_le_intermediate field_contains_finite
  have color_count_range : ∀ g ∈ log2_color_count, g ∈ Set.range (MvPolynomial.map (algebraMap var_index_eq ℂ)) := fun g hg =>
    coefficients_in_subfield_implies_map_range fun c hc => max_image_witness c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := ideal_geometry_conjectures.Z.polynomial_specialization.bounded_point_existence ideal_geometry_conjectures.Z.complex_endomorphism_extension.countable_field_transcendence_bound_result
    ideal_geometry_conjectures.Z.complex_endomorphism_extension.algebraic_independent_extension_to_complex_result var_index_eq h_countable_field q hq log2_color_count hgs color_count_range
  have q_pair : Ideal.map (MvPolynomial.map (algebraMap var_index_eq ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) var_index_eq →ₐ[var_index_eq] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨g_at_base, rfl⟩ := color_count_range g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_krull_dim_le_2 : ideal_transcendence_degree q = specialized_dimension var_index_eq x := by
    have h := (hB n var_index_eq field_contains_finite x).2
    rwa [q_pair] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic var_index_eq (x i)
  have h_mem_iff_alg : ∀ i, i ∈ J ↔ IsAlgebraic var_index_eq (x i) := fun i => by simp [J]
  have h_linear_map : ∀ i, i ∈ J → ∃ c : var_index_eq, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, field_contains_finite _ ((h_mem_iff_alg i).mp hi)⟩, rfl⟩
  have height_sum_bound_4 : ∀ i ∈ J, ∀ y ∈ complex_affine_variety q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := h_linear_map i hi
    have h1 : MvPolynomial.map (algebraMap var_index_eq ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have h_j_le_pow_n : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ complex_affine_variety q, y i = c := by
    intro i hi h
    apply hi
    rw [h_mem_iff_alg, hcst i h x hxq]
    have h2 : const_nat_is_pred i ∈ var_index_eq := max_image_witness _ (by simp)
    exact isAlgebraic_algebraMap (R := var_index_eq) (A := ℂ) ⟨const_nat_is_pred i, h2⟩
  have w_ne_zero_2 : {r : ℕ | bounded_coordinate_dependence (complex_affine_variety q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => ideal_geometry_conjectures.Z.height_bound_implication_chain.hecke_j_relation_base_case _⟩⟩
  obtain ⟨T1, boolean_component_adm, analytic_approx_2⟩ := Nat.sInf_mem w_ne_zero_2
  have h_hecke_relation_exists : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, j_related_by_hecke N (x i) (x a) := by
    intro i hi
    rcases analytic_approx_2 i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (h_j_le_pow_n i hi)
    · exact ⟨a, ha, N, abc_analytic_foundation.J.smith_normal_form_main_result_e N _ _ (hN x hxq)⟩
  have h_is_alg_adjoin : ∀ i, IsAlgebraic (IntermediateField.adjoin var_index_eq (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((h_mem_iff_alg i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := h_hecke_relation_exists i hi
      exact algebraic_over_adjoin_from_relation hQb ha (abc_analytic_foundation.J.smith_normal_form_main_result_e N _ _ hN)
  obtain ⟨I, h_subset_2, maximal_indep_subset, indep_subset_prop, h_card_bound_19⟩ := exists_maximal_independent_subset var_index_eq x T1 h_is_alg_adjoin
  by_cases moller_character_formula : ideal_transcendence_degree q = 0
  · have cubic_diophantine_bound_for_helper_fn : ∀ i, i ∈ J := fun i => (h_mem_iff_alg i).mpr (zero_transcendence_degree_implies_algebraic (h_krull_dim_le_2 ▸ moller_character_formula) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [moller_character_formula] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := h_linear_map i (cubic_diophantine_bound_for_helper_fn i)
      have h1 : MvPolynomial.map (algebraMap var_index_eq ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap var_index_eq ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [total_degree_preserved_under_map_transcendence_degree_bounds_3]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [map_mvpolynomial_vars_preserved]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) var_index_eq).vars ∪ (C c : MvPolynomial (Fin n) var_index_eq).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨parameter_y_at_least_one, hy1, y2, hy2, kernel_nonzero⟩ -
      exact absurd ((height_sum_bound_4 i (cubic_diophantine_bound_for_helper_fn i) parameter_y_at_least_one hy1).trans (height_sum_bound_4 i (cubic_diophantine_bound_for_helper_fn i) y2 hy2).symm) kernel_nonzero
  have h_card_bound_11 : I.Nonempty := by
    rw [← Finset.card_pos, h_card_bound_19, ← h_krull_dim_le_2]
    exact Nat.pos_of_ne_zero moller_character_formula
  have hpos : transcendence_setup_transcendence_approximation_main var_index_eq x J T1 I :=
    { homogeneous_independent_count_bound := h_countable_field, field_hom_surjective_on_algebraic := hQb, mem := h_mem_iff_alg, sub := h_subset_2, ne := h_card_bound_11, ind := maximal_indep_subset, alg := indep_subset_prop, polarization_data_result := h_hecke_relation_exists }
  obtain ⟨ξ, hD, h_pos_zero_two, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := sep_implies_finite n δ var_index_eq var_index_eq x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, hq_exists⟩ := hB n var_index_eq field_contains_finite ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap var_index_eq ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) var_index_eq →ₐ[var_index_eq] ℂ)) with q_zero_eq
  have h_eval_zero_14 : ξ ∈ complex_affine_variety Q := kernel_membership_of_eval var_index_eq ξ
  have p_mem_prime : ∀ F : MvPolynomial (Fin n) var_index_eq, aeval ξ F = 0 → MvPolynomial.map (algebraMap var_index_eq ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [q_zero_eq, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine h_finite_generators.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have h_dim_bound : b ∈ Set.range (MvPolynomial.map (algebraMap var_index_eq ℂ)) := coefficients_in_subfield_implies_map_range fun c hc => max_image_witness c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨index_three, rfl⟩ := h_dim_bound
    apply p_mem_prime
    refine hD.2.1 index_three ?_ ?_
    · rw [← total_degree_preserved_under_map_transcendence_degree_bounds_3]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have h_aeval_zero_in_q : ∀ F : MvPolynomial (Fin n) algebraic_closure_Q_galois_stabilizer_arithmetic, aeval ξ F = 0 → MvPolynomial.map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) F ∈ Q := by
    intro F hF
    have h1 := p_mem_prime (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* var_index_eq) F)
      (by rw [ideal_geometry_conjectures.Z.polynomial_specialization.aeval_inclusion_compat hQb]; exact hF)
    rwa [ideal_geometry_conjectures.Z.polynomial_specialization.map_inclusion_transitivity] at h1
  have h_agree_on_j : ∀ i ∈ J, ∀ y ∈ complex_affine_variety Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := h_linear_map i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) var_index_eq) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (p_mem_prime _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, h_intro_25, h_pair_10, h_maximal_indep⟩ := exists_disjoint_independent_complement ξ J
  have aeval_x_in_q : bounded_coordinate_dependence (complex_affine_variety Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => h_agree_on_j i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => ideal_geometry_conjectures.Z.height_bound_implication_chain.hecke_j_relation_base_case _⟩
      · obtain ⟨s, hs, N, hN⟩ := h_maximal_indep i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => ideal_geometry_conjectures.Z.polynomial_specialization.approximation_preserves_separation Q ξ h_aeval_zero_in_q N s i hN y hy⟩
  have h_psi_prop_2 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat S h_intro_25 h_pair_10
  have hgd : coordinate_excess Q ≤ coordinate_excess q := by
    have h1 : sInf {r : ℕ | bounded_coordinate_dependence (complex_affine_variety Q) r} ≤ S.card := Nat.sInf_le aeval_x_in_q
    unfold coordinate_excess
    rw [hq_exists, h_krull_dim_le_2, ← h_card_bound_19]
    omega
  have h_comap_eq_8 : Q = q := by
    by_contra kernel_nonzero
    have h1 := exists_orthogonal_nilpotent_element Q hQp hpQ (lt_of_le_of_ne hQq kernel_nonzero)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have const_in_ideal : ideal_transcendence_degree q = specialized_dimension var_index_eq ξ := h_comap_eq_8 ▸ hq_exists
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with aeval_injective | ⟨G, h_min_spec, find_spec_prop, h_witness_50, h_last_component_7⟩
    · have h1 := algebraically_independent_card_le_transcendence_degree aeval_injective
      omega
    · refine ⟨MvPolynomial.map (algebraMap var_index_eq ℂ) G, h_comap_eq_8 ▸ p_mem_prime G h_last_component_7, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => h_min_spec (MvPolynomial.map_injective _ (RingHom.injective (algebraMap var_index_eq ℂ))
          (h0.trans (map_zero _).symm))
      · rw [total_degree_preserved_under_map_transcendence_degree_bounds_3]
        exact find_spec_prop
      · rw [map_mvpolynomial_vars_preserved]
        intro i hi
        exact h_witness_50 i hi
  · rintro i k N ⟨parameter_y_at_least_one, hy1, y2, hy2, kernel_nonzero⟩ hN
    have h_not_mem : i ∉ J := fun hi => kernel_nonzero ((height_sum_bound_4 i hi parameter_y_at_least_one hy1).trans (height_sum_bound_4 i hi y2 hy2).symm)
    have xi_in_variety : ξ ∈ complex_affine_variety q := h_comap_eq_8 ▸ h_eval_zero_14
    exact h_pos_zero_two i k N h_not_mem (hN ξ xi_in_variety)

end

end transcendence_approximation_main.C
