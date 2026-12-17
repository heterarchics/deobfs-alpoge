module

public import Proofs.submodule_pseudo_emetric_space
public import Proofs.surjective_module_homomorphism

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : distance_structure_entropy_decomposition_determinant.{u} R) : M.tomatroid_structure_entropy_decomposition_determinant_2.sub_module_monotone_structure where
  le A B := M.rel A B = 0
  of_le := M.rel_eq_zero_of_le_modular_lattice_metric
  trans {_ _ A B C} h h' := le_zero_iff.1 ((rel_triangle_inequality_modular_lattice_metric_3 M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((rel_meet_le M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((rel_join_le M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((rel_le_of_monotone_val_preserving M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((rel_comap_le_ultrafilter_limit_completeness_2 M t _ _).trans h.le)

theorem rel_monotone_substitution {M : distance_structure_entropy_decomposition_determinant.{u} R} {A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle_inequality_modular_lattice_metric_3 M A A' B).trans (add_le_add le_rfl (rel_triangle_inequality_modular_lattice_metric_3 M A' B' B))

theorem pullback_quantale_structure {M : distance_structure_entropy_decomposition_determinant.{u} R} {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : distance_axioms_entropy_decomposition_determinant N r where
  rel_eq_zero_of_le_modular_lattice_metric {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.hom_map_inf_hom_submodule_lattice_action_2, hr, M.rel_eq_zero_of_le_modular_lattice_metric inf_le_right]
  rel_inf_eq_rel {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.hom_map_inf_hom_submodule_lattice_action_2, hr, hr, M.rel_inf_eq_rel]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.hom_map_inf_hom_submodule_lattice_action_2, ← φ.hom_map_inf_hom_submodule_lattice_action_2, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.graded_component_homomorphism_compat, ← φ.hom_map_sup_hom_submodule_lattice_action_2, ← φ.reindex_t_app, hr, hr, M.rel_map]

theorem separable_quantale_preserved {M N : distance_structure_entropy_decomposition_determinant.{u} R} (hM : M.distance_completeness) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.distance_completeness :=
  cauchy_implies_convergent fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := full_limit_construction hM (A := A) (by simpa only [cauchy_seq_iff_rel_epsilon, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2, ← hA, hr] using hB⟩

theorem uniform_rank_formula (M : distance_structure_entropy_decomposition_determinant.{u} R) (h : M.distance_completeness) : ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.tomatroid_structure_entropy_decomposition_determinant_2.surjective_hom_preserves_le (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (rel_monotone_substitution ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (rel_monotone_substitution ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : distance_structure_entropy_decomposition_determinant.{u} R := .of_fintype_sum N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (pullback_quantale_structure φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, separable_quantale_preserved (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {N : distance_structure_entropy_decomposition_determinant.{u} R} {P : strict_complete_distance.{u} R} {φ : M.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} {ψ : M.Hom P.tomatroid_structure_entropy_decomposition_determinant_2} {c : ℝ≥0}

theorem dense_image_implies_sequential_approximation (hφ : ∀ B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_const_mul_ennreal_ultrafilter_limit_completeness_2 {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem scaled_relation_preserves_convergence (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have cauchy_schwarz_pos_def : CauchySeq fun n => ψ.app ι (A₀ n) := cauchy_seq_iff_rel_epsilon.2 fun ε hε => by
    have lim := tendsto_const_mul_ennreal_ultrafilter_limit_completeness_2 c (tendsto_rel_of_tendsto_submodule_emetric_space_2 (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [rel_self_zero_submodule_relation_properties, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := full_limit_construction P.complete cauchy_schwarz_pos_def
  refine ⟨C, fun A hA => tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 ?_⟩
  have of_target : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edist_eq_rel_add_rel, h, ← mul_add, rel_self_zero_submodule_relation_properties, add_zero, mul_zero] using tendsto_const_mul_ennreal_ultrafilter_limit_completeness_2 c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edist_eq_rel_add_rel] using of_target.add (tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem partial_choice_extension (hφ : ∀ ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom P.tomatroid_structure_entropy_decomposition_determinant_2, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => dense_image_implies_sequential_approximation (hφ ι)
  choose f hf using fun ι [Fintype ι] B => scaled_relation_preserves_convergence (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    tendsto_submodule_unique_limit (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom P.tomatroid_structure_entropy_decomposition_determinant_2 :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine tendsto_submodule_unique_limit (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_sup_submodule hA hB)) ?_
            simpa using tendsto_sup_submodule (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine tendsto_submodule_unique_limit (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_inf_of_pair hA hB)) ?_
            simpa using tendsto_inf_of_pair (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      graded_component_homomorphism_compat {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine tendsto_submodule_unique_limit (hf κ _ (fun n => (A n).map t) (by simpa only [φ.graded_component_homomorphism_compat] using tendsto_map_of_tendsto t hA)) ?_
        simp only [ψ.graded_component_homomorphism_compat]
        exact tendsto_map_of_tendsto t (hf ι X A hA)
      reindex_t_app {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine tendsto_submodule_unique_limit (hf ι _ (fun n => (A n).reindex_T t)
          (by simpa only [φ.reindex_t_app] using tendsto_matrix_column t hA)) ?_
        simp only [ψ.reindex_t_app]
        exact tendsto_matrix_column t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => matroid_structure_entropy_decomposition_determinant_2.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_rel_of_tendsto_submodule_emetric_space_2 (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_const_mul_ennreal_ultrafilter_limit_completeness_2 c (tendsto_rel_of_tendsto_submodule_emetric_space_2 hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine tendsto_submodule_unique_limit ?_ (hf ι X A hA)
    simpa only [tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2, ← ext', scale, ← mul_add, mul_zero] using tendsto_const_mul_ennreal_ultrafilter_limit_completeness_2 c (tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.1 hA)
end Extend

end entropy_decomposition_determinant.ultrafilter_limit_completeness
