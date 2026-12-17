module

public import Proofs.submodule_relation_properties
public import Proofs.ultrafilter_limit_diagonalization

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → distance_structure_entropy_decomposition_determinant.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_limUnder_2 (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def limUnder_relation (A B : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (matroid_structure_entropy_decomposition_determinant_2.piLift_sections A i) (matroid_structure_entropy_decomposition_determinant_2.piLift_sections B i)

theorem tendsto_limUnder_relation (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (limUnder_relation 𝒰 M (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S) (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule T))) := by
  rw [limUnder_relation, matroid_structure_entropy_decomposition_determinant_2.piLift_sections_right_inverse, matroid_structure_entropy_decomposition_determinant_2.piLift_sections_right_inverse]
  exact tendsto_limUnder_2 𝒰 _

theorem limUnder_relation_is_pseudo_metric : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2) (limUnder_relation 𝒰 M) where
  rel_eq_zero_of_le_modular_lattice_metric {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 A
    obtain ⟨T, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 B
    refine tendsto_nhds_unique (tendsto_limUnder_relation 𝒰 M S T) ?_
    simp only [fun i => (M i).rel_eq_zero_of_le_modular_lattice_metric (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_order_preserving_iff.1 h i), tendsto_const_nhds]
  rel_inf_eq_rel {ι _} A B := by
    obtain ⟨S, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 A
    obtain ⟨T, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 B
    rw [← matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_meet]
    refine tendsto_nhds_unique (tendsto_limUnder_relation 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel] using tendsto_limUnder_relation 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 A
    obtain ⟨T, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 B
    obtain ⟨V, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 C
    refine tendsto_nhds_unique (tendsto_limUnder_relation 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_order_preserving_iff.1 h i) (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_order_preserving_iff.1 h' i)] using
      (tendsto_limUnder_relation 𝒰 M S T).add (tendsto_limUnder_relation 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 A
    obtain ⟨T, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 B
    rw [← matroid_structure_entropy_decomposition_determinant_2.piLift_map_commute, ← matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_join, ← matroid_structure_entropy_decomposition_determinant_2.piLift_vmap_commute]
    refine tendsto_nhds_unique (tendsto_limUnder_relation 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, distance_structure_entropy_decomposition_determinant.rel_map] using tendsto_limUnder_relation 𝒰 M S fun i => (T i).reindex_T t

abbrev pre : distance_structure_entropy_decomposition_determinant.{u} R := distance_structure_entropy_decomposition_determinant.of_fintype_sum (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2) (limUnder_relation 𝒰 M) (limUnder_relation_is_pseudo_metric 𝒰 M)

def sym (N : distance_structure_entropy_decomposition_determinant.{u} R) (A B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem sym_triangle_inequality_ultraproduct_pseudo_metric_completeness_2 (N : distance_structure_entropy_decomposition_determinant.{u} R) (A B C : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.rel_triangle_inequality_modular_lattice_metric_3 A B C) (N.rel_triangle_inequality_modular_lattice_metric_3 C B A)

theorem sym_tendsto_limit_ultraproduct_pseudo_metric_completeness_2 (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S) (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule T))) :=
  (tendsto_limUnder_relation 𝒰 M S T).add (tendsto_limUnder_relation 𝒰 M T S)

theorem sym_limit_bound_ultraproduct_pseudo_metric_completeness_2 {N : distance_structure_entropy_decomposition_determinant.{u} R} {T : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (sym_triangle_inequality_ultraproduct_pseudo_metric_completeness_2 N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem cauchy_sequence_limit_exists {N : distance_structure_entropy_decomposition_determinant.{u} R} (T : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.distance_completeness) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).full_limit_construction T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => sym_limit_bound_ultraproduct_pseudo_metric_completeness_2 hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem ultraproduct_cauchy_limit (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).distance_completeness)
    (S : ℕ → ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule (S j)) (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have of_target : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((sym_tendsto_limit_ultraproduct_pseudo_metric_completeness_2 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := ultrafilter_diagonalization 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (of_target n)
  choose B hB using fun i => cauchy_sequence_limit_exists (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule B, fun j => le_of_tendsto (sym_tendsto_limit_ultraproduct_pseudo_metric_completeness_2 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem cauchy_implies_complete {N : distance_structure_entropy_decomposition_determinant.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.distance_completeness := by
  refine distance_structure_entropy_decomposition_determinant.cauchy_implies_convergent fun ι _ A hA => ?_
  have cauchy_schwarz_pos_def : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using cauchy_schwarz_pos_def
  have h_le_partial_sups : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (h_le_partial_sups le_rfl) _ (h_le_partial_sups l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (sym_triangle_inequality_ultraproduct_pseudo_metric_completeness_2 N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (h_le_partial_sups le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem ultraproduct_complete (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).distance_completeness) :
    (pre 𝒰 M).distance_completeness := by
  refine cauchy_implies_complete ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 (A n)
  obtain rfl : A = fun n => matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule (S n) := funext fun n => (hS n).symm
  exact ultraproduct_cauchy_limit 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem uniform_rank_formula (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).distance_completeness) :
    ∃ (N : strict_complete_distance.{u} R) (φ : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Hom N.tomatroid_structure_entropy_decomposition_determinant_2), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S)) (φ.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).uniform_rank_formula (ultraproduct_complete 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ tendsto_limUnder_relation 𝒰 M S T⟩

end entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
