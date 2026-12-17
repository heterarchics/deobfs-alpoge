module

public import Proofs.submodule_edist_convergence
public import Proofs.ordered_module_surjection

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_antitone {M : distance_structure_entropy_decomposition_determinant.{u} R} {A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle_ineq M A A' B).trans (add_le_add le_rfl (rel_triangle_ineq M A' B' B))

def congr (M : distance_structure_entropy_decomposition_determinant.{u} R) : M.tomatroid_structure_entropy_decomposition_determinant_4.SubmoduleRelation where
  le A B := M.rel A B = 0
  of_le := fun h => M.rel_zero_of_le h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((rel_antitone (A := A) (A' := B) (B := C) h (M.rel_zero_of_le le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((rel_meet_contract M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((rel_join_contract M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((rel_monotone_map_le M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((rel_monotone_under_map M t _ _).trans_eq h)

theorem rel_pullback_complete {M : distance_structure_entropy_decomposition_determinant.{u} R} {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : distance_axioms_entropy_decomposition_determinant N r := by
  constructor
  · intro ι _ X Y hXY
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
    exact M.rel_zero_of_le inf_le_right
  · intro ι _ X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← InfHomClass.map_inf, hr, hr, M.rel_inf_eq_rel]
  · intro ι _ X Y Z morphism_eq_z hYX
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf morphism_eq_z (morphism_eq_z.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← matroid_structure_entropy_decomposition_determinant_4.Hom.eval_map_commutes_group_action_estimates, ← SupHomClass.map_sup, ← matroid_structure_entropy_decomposition_determinant_4.Hom.reindex_t_app, hr, hr, M.rel_map]

private theorem lift_monotone_seq_surj_sup_hom {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

theorem rel_complete_of_surj_hom {M N : distance_structure_entropy_decomposition_determinant.{u} R} (hM : M.distance_completeness) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.distance_completeness := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_succ_le_pow_two⟩ := lift_monotone_seq_surj_sup_hom (hs ι) hA
    obtain rfl := funext h_succ_le_pow_two
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, h_succ_le_pow_two⟩ := lift_monotone_seq_surj_sup_hom (α := (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)ᵒᵈ)
      (β := (N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (h_succ_le_pow_two n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

theorem exists_faithful_embedding (M : distance_structure_entropy_decomposition_determinant.{u} R) (h : M.distance_completeness) :
    ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := matroid_structure_entropy_decomposition_determinant_4.exists_surjective_hom_preserving_le M.tomatroid_structure_entropy_decomposition_determinant_4 (ultrafilter_limit_completeness.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (rel_antitone (key (e _)) (key (e _).symm))
      (rel_antitone (key (e _).symm) (key (e _)))
  let P : distance_structure_entropy_decomposition_determinant.{u} R := distance_structure_entropy_decomposition_determinant.of_exists_and_bound N r (rel_pullback_complete φ hs hr)
  refine ⟨{ todistance_structure_entropy_decomposition_determinant := P, strict := ?_, complete := rel_complete_of_surj_hom (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {N : distance_structure_entropy_decomposition_determinant.{u} R} {P : strict_complete_distance.{u} R} {φ : M.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} {ψ : M.Hom P.tomatroid_structure_entropy_decomposition_determinant_4}
  {c : ℝ≥0}

theorem dense_image_tendsto_seq (hφ : ∀ B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem tendsto_const_mul_ennreal_ultrafilter_limit_completeness_3 {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem edist_scaled_by_rel
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [edist_def_unfold, edist_def_unfold, h, h, mul_add]

theorem tendsto_preserved_under_scaled_rel
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (edist_scaled_by_rel h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using ultrafilter_limit_completeness.tendsto_const_mul_ennreal_ultrafilter_limit_completeness_3 c hb₀⟩
  obtain ⟨C, hC⟩ := existence_of_phi_good_function_structure P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (ultrafilter_limit_completeness.tendsto_const_mul_ennreal_ultrafilter_limit_completeness_3 c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← edist_scaled_by_rel h]
  exact edist_triangle _ _ _

theorem base_change_nonempty
    (hφ : ∀ ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom P.tomatroid_structure_entropy_decomposition_determinant_4, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) => dense_image_tendsto_seq (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) => tendsto_preserved_under_scaled_rel (h ι) ⟨_, ha ι B⟩
  have F_unfold (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    tendsto_submodule_unique (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom P.tomatroid_structure_entropy_decomposition_determinant_4 :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => tendsto_submodule_unique (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using sup_tendsto (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              sup_tendsto (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => tendsto_submodule_unique (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using inf_tendsto (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              inf_tendsto (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using F_unfold ι ⊤
          map_bot' := by simpa using F_unfold ι ⊥ }
      eval_map_commutes_group_action_estimates := fun t X => tendsto_submodule_unique (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [matroid_structure_entropy_decomposition_determinant_4.Hom.eval_map_commutes_group_action_estimates] using map_matrix_continuous t (ha _ X)))
        (by simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.eval_map_commutes_group_action_estimates]; exact map_matrix_continuous t (hF _ _ _ (ha _ X)))
      reindex_t_app := fun t Y => tendsto_submodule_unique (hF _ _ (fun n => (a _ Y n).preimage_2 t)
        (by simpa only [matroid_structure_entropy_decomposition_determinant_4.Hom.reindex_t_app] using tendsto_mul_matrix t (ha _ Y)))
        (by simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.reindex_t_app]; exact tendsto_mul_matrix t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨F_unfold, fun ι _ X Y => tendsto_nhds_unique
    (ultraproduct_rel_tendsto (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using ultrafilter_limit_completeness.tendsto_const_mul_ennreal_ultrafilter_limit_completeness_3 c (ultraproduct_rel_tendsto (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, h_last_cond_3⟩
  refine matroid_structure_entropy_decomposition_determinant_4.Hom.ext fun ι _ X => tendsto_submodule_unique ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [edist_def_unfold, edist_def_unfold, h_last_cond_3, h_last_cond_3, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end entropy_decomposition_determinant.ultrafilter_limit_completeness
