import Proofs.transcendence_conditions
import Proofs.countable_field_embeddings
import Proofs.valuation_automorphism_lift
import Proofs.transcendence_basis_embedding_2

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_comap_integrality
open MvPolynomial IntermediateField Set Module derivation_approximation_framework
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {k F L K σ ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K]
omit [Field k] [Field F] [Algebra F L] [Algebra k K] in
theorem valuation_le_of_comap_le (φ : K →+* L) (O : ValuationSubring L) {a b : K} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)
theorem derivation_valuation_transfer_valuation_comap_integrality [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : tangent_space_structure z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (x : ι → K) (c : ℤ) {m : ℕ} {g : K}
    (h : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → tale_point_data D O m g (ht x O ^ c)) (O : ValuationSubring L) (height_data_distance : derivation_on_ideal_derivation_extension_algebraic F O) : tale_point_data D' O m (φ g) (ht (φ ∘ x) O ^ c) := by
  have := height_data_distance.1
  rcases valuation_ring_derivation_automorphism.epsilon_index φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [valuation_ring_derivation_automorphism.valuation_ratio_of_bases φ cm, show wronskian_2x2 D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, mul_one,
      show ht (φ ∘ x) O = 1 from le_antisymm (ht_monotone_in_diameter le_rfl fun i => (O.valuation_le_one_iff _).2 (t _)) (height_one_le_derivation_approximation_framework _ _), one_zpow]
    exact (O.valuation_le_one_iff _).2 (t g)
  obtain ⟨u, p, q⟩ := h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ height_data_distance.2 c'⟩
  obtain ⟨β, b, -, e⟩ := height_attained x (O.comap φ)
  have e' : O.valuation (φ β) = ht (φ ∘ x) O := by
    refine le_antisymm ?_ (ht_monotone_in_diameter ?_ fun i => valuation_le_of_comap_le φ O ((valuation_le_height x _ i).trans e.ge))
    · rcases b with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact height_one_le_derivation_approximation_framework _ _
      · exact valuation_le_height (φ ∘ x) O i
    · simpa only [map_one] using valuation_le_of_comap_le φ O (a := 1) (b := β) (by rw [map_one, e]; exact height_one_le_derivation_approximation_framework _ _)
  rw [← e, ← map_zpow₀, ← map_pow, ← map_mul] at q
  refine ⟨φ ∘ u, p, ?_⟩
  rw [valuation_ring_derivation_automorphism.valuation_ratio_of_bases φ cm, ← e']
  simpa only [map_mul, map_zpow₀, map_pow] using valuation_le_of_comap_le φ O q
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)
theorem restrict_total_degree_finrank_bound (U : Submodule k K) (h : U.FG) : finrank F (Submodule.span F (j '' U)) ≤ finrank k U := by
  haveI : Module.Finite k U := Module.Finite.iff_fg.2 h
  obtain ⟨B⟩ : Nonempty (Basis (Fin (finrank k U)) k U) := ⟨finBasis k U⟩
  have le : Submodule.span F (j '' U) ≤ Submodule.span F (range fun i => j (B i)) := Submodule.span_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    have := congrArg (fun a : U => j a) (B.sum_repr ⟨g, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  haveI := FiniteDimensional.span_of_finite F (finite_range fun i => j (B i))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
theorem adjoin_composition_surjective_valuation_comap_integrality (h : adjoin F (range j) = ⊤) {z : ι → K} (e : adjoin k (range z) = ⊤) : adjoin F (range (j ∘ z)) = ⊤ :=
  top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun _ =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩))) trivial)))
end
theorem opaque_combinatorial_main_implication (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (to_function : derivation_approximation_framework.main_height_theorem_statement) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.main_implication_chain_transcendence_main_conjectures_3 := by
  rintro main_result_93 ⟨c, cc, h⟩
  refine ⟨c, cc, fun s k _ _ scale_integer_matrix K _ _ ge n hn z D l u n0 f top ⟨P, P0, bounded_degree_representability, transcendence_degree_inequalities⟩ ⟨integral_operator_analytic, u0, unit_determinant_in_group, atom_2⟩ _ => ?_⟩
  have := mv_poly_zero_coeff dual_algebraic_closure_Q k
  have : Countable dual_algebraic_closure_Q := countable_field_embeddings.countable_algebraic_extension ℚ dual_algebraic_closure_Q
  have : Countable k := by
    obtain ⟨T, hT⟩ := id scale_integer_matrix
    have := countable_field_embeddings.countable_adjoin (F := dual_algebraic_closure_Q) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := dual_algebraic_closure_Q) (E := k)).surjective.countable
  obtain ⟨e⟩ := countable_field_embeddings.pair_shift k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K f.fg ℂ
  have top' := adjoin_composition_surjective_valuation_comap_integrality j fr.1 top
  obtain ⟨D', f', -⟩ := (main_result_6_2 ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (dvr_transcendence_basis_embedding.transcendence_basis_from_generic fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => derivation_valuation_transfer_valuation_comap_integrality (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (dvr_transcendence_basis_embedding.swap_sum_components j f.tb f.dual f'.dual) z a
  refine h s L (to_function.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans bounded_degree_representability, ?_⟩ ⟨integral_operator_analytic, (map_ne_zero j).2 u0, fun O d => ?_, fun b index_three => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [transcendence_degree_inequalities, map_zero])
  · exact (up (-1) l u (fun O d => (unit_determinant_in_group O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [valuation_ring_derivation_main_theorem k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (restrict_total_degree_finrank_bound j _ (main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg (Fin n) _ D f _).1).trans (atom_2 b index_three)
  · obtain ⟨g, g_at_base, hg⟩ := main_result_93 k K f.fg (Fin n) _ D f scale_integer_matrix l integral_operator_analytic ((Submodule.ne_bot_iff _).2 ⟨u, pred_intersection_iff.2 fun O d => (unit_determinant_in_group O d).mono (inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 g_at_base, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (log_height_monomial_bound (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end transcendence_main_conjectures.valuation_comap_integrality
