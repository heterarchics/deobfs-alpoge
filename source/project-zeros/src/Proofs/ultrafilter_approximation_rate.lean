module

public import Proofs.interpolation_inequality
public import Proofs.ultrafilter_limit_bounds_2
import Proofs.scaling_tag_identities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} {r r' : tagged_rmk C R}

theorem N_invariant_under_equivalence [𝒰.NeBot] (h : asymptotic_convergence_condition F 𝒰 s u t r) (h' : asymptotic_convergence_condition F 𝒰 s u t r') {ι κ : Type}
    [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem relation_transitivity_substitution [𝒰.NeBot] (h : asymptotic_convergence_condition F 𝒰 s u t r) (h' : asymptotic_convergence_condition F 𝒰 s u t r')
    (h'' : asymptotic_convergence_condition F 𝒰 s' u t r') : asymptotic_convergence_condition F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [N_invariant_under_equivalence h h' b a m]
  exact h'' b a m
end unique

attribute [local irreducible] asymptotic_convergence_condition

structure main_construction_data_additive_combinatorics_sieve (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, weighted_family (𝒜 σ)) (c₀ : C) (r : tagged_rmk C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  max_distance : uniformly_bounded_family (𝒱 : Filter S) u
  pair_equality_indicator : uniform_bounded_ratio F (𝒱 : Filter S) u fun (_ : Unit) σ => weighted_family.pair_bounded (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).witt_vector_construction
  asymptotic_conv : asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S)) 1 (indexed_family_evaluation u)
    (fun _ z => weighted_family.pair_bounded (𝒜 z.2)) r

section two_element_finset
variable {A B : Type} [Fintype A] [Fintype B]

theorem of_A_is_zero : (weighted_family.pair_bounded A).max_distance = 0 := by
  simp [weighted_family.max_distance, weighted_family.pair_bounded]

theorem equiv_smul_type {e : weighted_family A} (h : e.witt_vector_construction) {t : ℝ} (ht : 0 ≤ t) : (e.scaling t).witt_vector_construction :=
  ⟨(h.1.scaling ht).trans (weighted_family.equiv_smul_type t).1, (weighted_family.equiv_smul_type t).2.trans (h.2.scaling ht)⟩

theorem equiv_product_type {e : weighted_family A} {e' : weighted_family B} (h : e.witt_vector_construction) (h' : e'.witt_vector_construction) : (e.mul e').witt_vector_construction :=
  ⟨(h.1.mul h'.1).trans weighted_family.equiv_product_type.1, weighted_family.equiv_product_type.2.trans (h.2.mul h'.2)⟩

end two_element_finset

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, weighted_family (𝒜 σ)} {c₀ : C} {r : tagged_rmk C Unit}

theorem exists_ring_homomorphism (hF : F.diophantine_approximation_main_4) (hu : uniformly_bounded_family (𝒱 : Filter S) u)
    (hb : uniform_bounded_ratio F (𝒱 : Filter S) u fun (_ : Unit) σ => weighted_family.pair_bounded (𝒜 σ)) :
    ∃ r : tagged_rmk C Unit, r.rmk_exp_scaling ∧
      ∀ s > (0 : ℝ), asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S)) s
        (indexed_family_evaluation u) (fun _ z => weighted_family.pair_bounded (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := existence_of_special_element_with_limit hF hu (t := fun (_ : Unit) σ => weighted_family.pair_bounded (𝒜 σ))
    (fun _ => ⟨0, .of_forall fun _ => of_A_is_zero.le⟩) hb
  exact ⟨r, hr, fun s hs => asymptotic_convergence_condition.congr F hs (h s hs)
    (fun _ => .of_forall fun _ => ⟨.norm_self_le _, .norm_self_le _⟩)
    fun _ => .of_forall fun _ => weighted_family.equiv_smul_type _⟩

namespace main_construction_data_additive_combinatorics_sieve
variable (hF : F.diophantine_approximation_main_4) (W : main_construction_data_additive_combinatorics_sieve F 𝒱 u c₀ r)
include W

include hF in
theorem approximation_holds_for_positive_s {s : ℝ} (hs : 0 < s) :
    asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S)) s
      (indexed_family_evaluation u) (fun _ z => weighted_family.pair_bounded (𝒜 z.2)) r := by
  obtain ⟨_, _, h⟩ := exists_ring_homomorphism hF W.max_distance W.pair_equality_indicator
  exact relation_transitivity_substitution W.asymptotic_conv (h 1 one_pos) (h s hs)

include hF in
theorem N_scales_by_exp {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C)
    (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', hr', h⟩ := exists_ring_homomorphism hF W.max_distance W.pair_equality_indicator
  simp only [N_invariant_under_equivalence W.asymptotic_conv (h 1 one_pos)]
  simpa [Function.comp_def, Tag.up] using hr'.col b (fun i => ⟨a i, 0⟩) m c

theorem eventually_nonempty_family_norm_scaling_approximation_3 : ∀ᶠ z in (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  product_ultrafilter_eventually.2 (.of_forall fun _ => W.nonempty)

theorem eventually_property_norm_scaling_approximation : ∀ᶠ z in (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S)), (indexed_family_evaluation u c₀ z).witt_vector_construction :=
  product_ultrafilter_eventually.2 <| .of_forall fun _ => W.plain.mono fun _ h => equiv_smul_type h (by positivity)

theorem kernel_pairing_r0_pc : r.stab_one ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (asymptotic_convergence_condition.stab_one F W.asymptotic_conv c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.eventually_property_norm_scaling_approximation, W.eventually_nonempty_family_norm_scaling_approximation_3] with z hp hn
  have := hn
  exact (bilinear_form_trivial_expectation F zero_le_one 1).symm.trans (le_antisymm
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F (bilinear_form_congr (.norm_self_le _) hp.2) one_pos)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F (bilinear_form_congr (.norm_self_le _) hp.1) one_pos))

include hF in
theorem norm_scaling_inequality {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have hq : ∀ i i', Matrix.fromRows (1 : Matrix ι ι ℚ) (0 : Matrix ρ ι ℚ) i i' ≠ 0 →
      a i' ≤ Sum.elim a (fun _ : ρ => (⟨c₀, 0⟩ : Tag C)) i := by
    rintro (i | i) i' h <;> simp [Matrix.one_apply] at h
    subst h
    exact le_rfl
  have hD : (r.N (fun _ : ρ => ⟨(), 0⟩) a v : ℝ) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) := by
    have h := r.col (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) _ a (Matrix.fromCols v 1) _ hq
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at h
    exact_mod_cast h
  have hf := interpolation_inequality F W.eventually_nonempty_family_norm_scaling_approximation_3 W.max_distance.bounded_implies_tendsto_product W.eventually_property_norm_scaling_approximation h0 h1 (W.approximation_holds_for_positive_s hF h0)
    W.asymptotic_conv a v
  simp only [div_one] at hf
  have hm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) (sub_nonneg.2 hD) (sub_add_cancel 1 l)
  linarith

include hF in
theorem exists_induced_product_hom : ∃ r₂ : tagged_rmk (C × C) Unit,
    main_construction_data_additive_combinatorics_sieve F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ) (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have delta_bound_hypothesis : uniformly_bounded_family (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.max_distance c.1
    obtain ⟨B', hB'⟩ := W.max_distance c.2
    exact ⟨max B B', (hB.and hB').mono fun _ h => (weighted_family.mul_weight_eq_max _ _).trans_le (max_le_max h.1 h.2)⟩
  have h_lift_preserves_pair : uniform_bounded_ratio F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => weighted_family.pair_bounded (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.pair_equality_indicator c.1 ()
    obtain ⟨B', hB'⟩ := W.pair_equality_indicator c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    dsimp only
    rw [scaling_tag_identities.smul_mul_smul_2]
    refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F (bilinear_form_congr ((weighted_family.equiv_product_type (A := 𝒜 σ) (B := 𝒜 σ)).2.scaling hη.1.le)
      (.norm_self_le _)) one_pos).trans ?_
    rw [scaling_tag_identities.smul_mul_smul_2, ex_mul_multiplicativity F]
    exact mul_le_mul h.1 h.2 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..) ((flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..).trans h.1)
  obtain ⟨r₂, -, hr₂⟩ := exists_ring_homomorphism hF delta_bound_hypothesis h_lift_preserves_pair
  refine ⟨r₂, ⟨W.nonempty.mono fun _ ⟨x⟩ => ⟨(x, x)⟩, delta_bound_hypothesis, h_lift_preserves_pair,
    W.plain.mono fun _ h => equiv_product_type h h, hr₂ 1 one_pos⟩, fun {ι ρ ι' ρ'} _ _ _ _ a v a' v' => ?_⟩
  have h_approx_cond_14 : vanishing_weight_condition (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => weighted_family.pair_bounded (𝒜 z.2) :=
    fun _ => tendsto_const_nhds.congr fun _ => of_A_is_zero.symm
  have h₂ := asymptotic_convergence_condition.congr F one_pos (asymptotic_convergence_condition.pull F (hr₂ 1 one_pos) id fun _ : Unit × Unit => ())
    (u' := fun c z => (indexed_family_evaluation u c.1 z).mul (indexed_family_evaluation u c.2 z))
    (t' := fun _ z => (weighted_family.pair_bounded (𝒜 z.2)).mul (weighted_family.pair_bounded (𝒜 z.2)))
    (fun _ => .of_forall fun _ => by
      simp only [Function.comp_apply, id, indexed_family_evaluation, scaling_tag_identities.smul_mul_smul_2]
      exact ⟨.norm_self_le _, .norm_self_le _⟩)
    fun _ => .of_forall fun z => ⟨(weighted_family.equiv_product_type (A := 𝒜 z.2) (B := 𝒜 z.2)).2, weighted_family.equiv_product_type.1⟩
  have hm := asymptotic_convergence_condition.mul F one_pos W.asymptotic_conv W.asymptotic_conv h₂ W.max_distance.bounded_implies_tendsto_product h_approx_cond_14 W.max_distance.bounded_implies_tendsto_product h_approx_cond_14
    (W.eventually_nonempty_family_norm_scaling_approximation_3.mono fun _ h => ⟨h, h⟩) (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
    (fun _ : ρ' => (⟨(), 0⟩ : Tag Unit)) a' v'
  simp only [Tag.mul, add_zero] at hm ⊢
  exact hm
end main_construction_data_additive_combinatorics_sieve

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation
