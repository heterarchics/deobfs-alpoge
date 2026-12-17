import Mathlib
import Proofs.transcendence_submodules
import Proofs.alg_indep_transcendence
import Proofs.meromorphic_fraction_ring

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval

open Filter roth_type_height_bounds abc_analytic_foundation MvPolynomial
open ideal_geometry_conjectures.Z (hyp matrix_entrywise_analytic_complex_structure_analytic_matrices unit_interval germ_ring_hom_map)

noncomputable section

section Rank

variable {C F : Type} [Field C] [Field F] [Algebra C F]

def algebraic_closure_adjoin (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) : IntermediateField C F :=
  (algebraicClosure (IntermediateField.adjoin C S) F).restrictScalars C

theorem mem_algebraic_closure_adjoin_iff {S : Set F} {a : F} : a ∈ algebraic_closure_adjoin C S ↔ IsAlgebraic (IntermediateField.adjoin C S) a :=
  mem_algebraicClosure_iff

theorem algebraic_closure_adjoin_eq_matroid_closure (S : Set F) : (algebraic_closure_adjoin C S : Set F) = (AlgebraicIndependent.matroid C F).closure S :=
  Set.ext fun a => mem_algebraic_closure_adjoin_iff.trans (ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_matroid_closure_iff_adjoin S a).symm

theorem subset_algebraic_closure_adjoin (S : Set F) : S ⊆ algebraic_closure_adjoin C S := by
  rw [algebraic_closure_adjoin_eq_matroid_closure]
  exact (AlgebraicIndependent.matroid C F).subset_closure S (Set.subset_univ S)

theorem monotone_algebraic_closure_adjoin {S S' : Set F} (h : S' ⊆ algebraic_closure_adjoin C S) : algebraic_closure_adjoin C S' ≤ algebraic_closure_adjoin C S := by
  intro a ha
  have ha' : a ∈ (algebraic_closure_adjoin C S' : Set F) := ha
  change a ∈ (algebraic_closure_adjoin C S : Set F)
  rw [algebraic_closure_adjoin_eq_matroid_closure] at h ha' ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h ha'

theorem radical_stability_algebraic_closure {S : Set F} {a : F} {r : ℕ} (hr : 0 < r) (h : a ^ r ∈ algebraic_closure_adjoin C S) : a ∈ algebraic_closure_adjoin C S :=
  mem_algebraic_closure_adjoin_iff.2 ((mem_algebraic_closure_adjoin_iff.1 h).of_pow hr)

theorem division_closure_in_K {K : IntermediateField C F} {f p q : F} (hp : p ∈ K) (hq : q ∈ K) (zero_character_bounded_denominator : q ≠ 0)
    (h : f * q = p) : f ∈ K := by
  rw [eq_div_of_mul_eq zero_character_bounded_denominator h]
  exact K.div_mem hp hq

theorem trans_degree_bound_by_spanning {ι κ : Type} [Fintype κ] (x : ι → F) (g : κ → F) (h : ∀ i, x i ∈ algebraic_closure_adjoin C (Set.range g)) :
    height_of_evaluation C x ≤ Fintype.card κ := by
  have h1 : Set.range x ⊆ (AlgebraicIndependent.matroid C F).closure (Set.range g) := by
    rw [← algebraic_closure_adjoin_eq_matroid_closure]
    exact Set.range_subset_iff.2 h
  have h2 : ideal_geometry_conjectures.rank_in_subset C (Set.range x) ≤ (Fintype.card κ : ℕ∞) :=
    (((AlgebraicIndependent.matroid C F).eRk_mono h1).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans ((Matroid.eRk_le_encard _ _).trans (by
        rw [← Set.image_univ]
        exact (Set.encard_image_le _ _).trans (by simp)))
  exact ENat.toNat_le_of_le_natCast h2

theorem independent_subset_lower_bound_trans_degree {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → F) (f : κ → ι)
    (h : AlgebraicIndependent C fun k => x (f k)) : Fintype.card κ ≤ height_of_evaluation C x := by
  have h1 : (AlgebraicIndependent.matroid C F).Indep (Set.range fun k => x (f k)) := h.to_subtype_range
  have h2 : (Fintype.card κ : ℕ∞) ≤ ideal_geometry_conjectures.rank_in_subset C (Set.range x) := by
    refine le_trans (le_of_eq ?_) (h1.encard_le_eRk_of_subset (Set.range_subset_iff.2 fun k => ⟨f k, rfl⟩))
    rw [← Set.image_univ, h.injective.encard_image]
    simp
  have h3 : ideal_geometry_conjectures.rank_in_subset C (Set.range x) ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne (Matroid.eRk_le_encard _ _)
  simpa [height_of_evaluation] using ENat.toNat_le_toNat h2 h3

theorem non_algebraic_implies_positive_trans_degree {ι : Type} [Fintype ι] (x : ι → F) {i : ι} (h : ¬ IsAlgebraic C (x i)) : 0 < height_of_evaluation C x := by
  have := independent_subset_lower_bound_trans_degree x (fun _ : Unit => i) ((algebraicIndependent_singleton_iff ()).2 h)
  rwa [Fintype.card_unit] at this

theorem transcendence_degree_bound_via_map (h4 : galois_sum_bound_prop) {C' F' ι κ : Type} [Field C'] [Field F'] [Algebra C' F'] [Fintype ι] [Fintype κ]
    (φ : C →+* C') (x : ι → F) (y : ι → F') (f : κ → ι)
    (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    height_of_evaluation C' (fun k => y (f k)) ≤ height_of_evaluation C x := by
  obtain ⟨I, hI, hind, -⟩ := h4.2.2.2 C' F' κ fun k => y (f k)
  rw [← hI, ← Fintype.card_coe]
  refine independent_subset_lower_bound_trans_degree x (fun i : I => f i) (algebraicIndependent_iff.2 fun G hG => ?_)
  have h1 := h (rename (fun i : I => f i) G) (by rwa [aeval_rename])
  rw [eval₂_rename, ← eval₂_map] at h1
  exact map_injective φ φ.injective ((algebraicIndependent_iff.1 hind _ h1).trans (map_zero _).symm)

theorem dependent_pair_implies_algebraic_element {ι : Type} (d : ι → F)
    (h : ∀ e e', ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![d e, d e'] H = 0) :
    ∃ δ : F, ∀ e, d e ∈ algebraic_closure_adjoin C {δ} := by
  by_cases h0 : ∀ e, IsAlgebraic C (d e)
  · exact ⟨0, fun e => mem_algebraic_closure_adjoin_iff.2 ((h0 e).tower_top _)⟩
  push Not at h0
  obtain ⟨e0, he0⟩ := h0
  refine ⟨d e0, fun e => ?_⟩
  by_contra he
  obtain ⟨H, hH, hz⟩ := h e e0
  have h1 : AlgebraicIndependent C fun _ : Fin 1 => d e0 := (algebraicIndependent_singleton_iff 0).2 he0
  have h2 : Transcendental (Algebra.adjoin C (Set.range fun _ : Fin 1 => d e0)) (d e) := by
    rw [Set.range_const]
    exact fun h3 => he (mem_algebraic_closure_adjoin_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 h3))
  have h3 := (AlgebraicIndependent.option_iff.2 ⟨h1, h2⟩).comp (finSuccEquiv 1) (finSuccEquiv 1).injective
  have h4 : ((fun o : Option (Fin 1) => o.elim (d e) fun _ => d e0) ∘ finSuccEquiv 1) = ![d e, d e0] := by
    funext i
    fin_cases i <;> rfl
  rw [h4] at h3
  exact hH (algebraicIndependent_iff.1 h3 H hz)

end Rank

section Ultra

theorem germ_polynomial_expansion {C σ : Type} [Field C] (G : MvPolynomial σ (ideal_geometry_conjectures.Z.germ_abbrev C)) : ∃ isomorphism_data_affine_map_intertwining : ℕ → MvPolynomial σ C,
    ∀ (F : Type) [Field F] (φ : C →+* F) (y : ℕ → σ → F),
      eval₂ (germ_ring_hom_map φ) (approx_star y) G = Germ.ofFun fun m => eval₂ φ (y m) (isomorphism_data_affine_map_intertwining m) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    induction a using Germ.inductionOn with
    | _ c => exact ⟨fun m => MvPolynomial.C (c m), fun F _ φ y => by simp only [eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨fun m => p' m + q' m, fun F _ φ y => by simp only [eval₂_add, hp, hq]; rfl⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨fun m => p' m * X i, fun F _ φ y => by simp only [eval₂_mul, eval₂_X, hp]; rfl⟩

theorem germ_ring_hom_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    (germ_ring_hom_map g).comp (germ_ring_hom_map f) = germ_ring_hom_map (g.comp f) :=
  RingHom.ext fun a => Germ.inductionOn a fun _ => rfl

variable {C C' F F' : Type} [Field C] [Field C'] [Field F] [Field F'] [Algebra C F] [Algebra C' F']

theorem transcendence_degree_germ_bound (h4 : galois_sum_bound_prop) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ℕ → ι → F) (y : ℕ → ι → F')
    (f : κ → ι) (h : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι C, aeval (x m) G = 0 →
      eval₂ ((algebraMap C' F').comp φ) (y m) G = 0) : germ_transcendence_degree_roth_type_height_bounds C' (fun m k => y m (f k)) ≤ germ_transcendence_degree_roth_type_height_bounds C x := by
  let _ := germ_algebra_roth_type_height_bounds C F
  let _ := germ_algebra_roth_type_height_bounds C' F'
  refine transcendence_degree_bound_via_map h4 (germ_ring_hom_map φ) (approx_star x) (approx_star y) f fun G hG => ?_
  obtain ⟨isomorphism_data_affine_map_intertwining, measurable_g⟩ := germ_polynomial_expansion G
  have h1 : eval₂ (germ_ring_hom_map (algebraMap C F)) (approx_star x) G = 0 := hG
  change eval₂ ((germ_ring_hom_map (algebraMap C' F')).comp (germ_ring_hom_map φ)) (approx_star y) G = 0
  rw [measurable_g] at h1
  rw [germ_ring_hom_comp, measurable_g]
  refine (ideal_geometry_conjectures.Z.fraction_ring_meromorphic.seq_zero_iff_eventually_zero_fraction_ring_meromorphic _).2 ?_
  filter_upwards [h, (ideal_geometry_conjectures.Z.fraction_ring_meromorphic.seq_zero_iff_eventually_zero_fraction_ring_meromorphic _).1 h1] with m h2 h3
  exact h2 _ h3

def ring_hom_agreement_on_vanishing_elements (F : Type) [Field F] : F →+* ideal_geometry_conjectures.Z.germ_abbrev F := (Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F)

theorem transcendence_degree_constant_germ_bound (h4 : galois_sum_bound_prop) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ι → F) (y : ι → F')
    (f : κ → ι) (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    germ_transcendence_degree_roth_type_height_bounds C' (fun (_ : ℕ) k => y (f k)) ≤ height_of_evaluation C x := by
  let _ := germ_algebra_roth_type_height_bounds C' F'
  refine transcendence_degree_bound_via_map h4 ((ring_hom_agreement_on_vanishing_elements C').comp φ) x (fun i => ring_hom_agreement_on_vanishing_elements F' (y i)) f fun G hG => ?_
  have h1 := congrArg (ring_hom_agreement_on_vanishing_elements F') (h G hG)
  rw [map_zero, eval₂_comp_left] at h1
  exact h1

def fraction_ring_embedding (C : Type) {A κ : Type} [Field C] [CommRing A] [Algebra C A] (g : κ → A) (f : A) : Prop :=
  ∃ p ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g),
    ∃ q ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g), q ≠ 0 ∧ f * q = p

theorem transcendence_degree_integral_bound {A ι κ : Type} [CommRing A] [Algebra C A] [Fintype κ] (ψ : A →ₐ[C] F) (hψ : Function.Injective ψ)
    (g : ℕ → κ → A) (f : ℕ → ι → A) (h : ∀ i, ∀ᶠ m in hyp, fraction_ring_embedding C (g m) (f m i)) :
    germ_transcendence_degree_roth_type_height_bounds C (fun m i => ψ (f m i)) ≤ Fintype.card κ := by
  let _ := germ_algebra_roth_type_height_bounds C F
  refine trans_degree_bound_by_spanning _ (approx_star fun m k => ψ (g m k)) fun i => ?_
  have h_linear_map : ∀ c : ℕ → Option κ → C, (Germ.ofFun fun m => ψ (∑ o, c m o • Option.elim o 1 (g m)) : ideal_geometry_conjectures.Z.germ_abbrev F) ∈
      algebraic_closure_adjoin (ideal_geometry_conjectures.Z.germ_abbrev C) (Set.range (approx_star fun m k => ψ (g m k))) := fun c => by
    have he : (fun m => ψ (∑ o, c m o • Option.elim o 1 (g m))) =
        ∑ o, (fun m => algebraMap C F (c m o)) * fun m => ψ (Option.elim o 1 (g m)) := by
      funext m
      simp [Algebra.smul_def]
    change Germ.coeRingHom hyp _ ∈ _
    rw [he, map_sum]
    refine sum_mem fun o _ => ?_
    rw [map_mul]
    refine mul_mem ((algebraic_closure_adjoin _ _).algebraMap_mem (Germ.ofFun fun m => c m o)) ?_
    cases o with
    | none =>
      simp only [Option.elim_none, map_one]
      exact one_mem _
    | some k => exact subset_algebraic_closure_adjoin _ ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := ideal_geometry_conjectures.Z.fraction_ring_meromorphic.eventually_exists_choice_function (β := (Option κ → C) × (Option κ → C))
    (Q := fun m c => ∑ o, c.2 o • Option.elim o 1 (g m) ≠ 0 ∧
      f m i * ∑ o, c.2 o • Option.elim o 1 (g m) = ∑ o, c.1 o • Option.elim o 1 (g m)) ((h i).mono (by
    rintro m ⟨p, hp, q, hq, h0, h1⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hp
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hq
    exact ⟨(a, b), h0, h1⟩))
  refine division_closure_in_K (h_linear_map fun m => (c m).1) (h_linear_map fun m => (c m).2) (fun h0 => ?_) ?_
  · obtain ⟨m, h1, h2⟩ := (hc.and ((ideal_geometry_conjectures.Z.fraction_ring_meromorphic.seq_zero_iff_eventually_zero_fraction_ring_meromorphic _).1 h0)).exists
    exact h1.1 (hψ (h2.trans (map_zero ψ).symm))
  · refine Germ.coe_eq.2 (hc.mono fun m hm => ?_)
    exact (map_mul ψ _ _).symm.trans (congrArg ψ hm.2)

end Ultra

section Lattice

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integer_module_rank_bound (h2 : etale_lifting) (B L : Submodule ℤ (ι → ℤ)) {κ : Type} [Fintype κ] (a : κ → ι → ℤ)
    (h : ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) :
    ∃ T : Finset κ, submodule_rank_roth_type_height_bounds (B ⊔ L) ≤ T.card + submodule_rank_roth_type_height_bounds B ∧
      ∀ lam : T → ℤ, (fun j => ∑ l, lam l * a l j) ∈ B → lam = 0 := by
  classical
  obtain ⟨T, hT, hind⟩ := (h2 ι B L).2.2.2.2.2 κ a h
  refine ⟨T, hT, fun lam is_homogeneous_2 => funext fun l => ?_⟩
  have := hind ℚ (fun k => if hk : k ∈ T then (lam ⟨k, hk⟩ : ℚ) else 0) (Submodule.subset_span ⟨_, is_homogeneous_2, by
    funext j
    rw [← Finset.sum_coe_sort, Finset.sum_apply]
    simp⟩) l l.2
  simpa using this

theorem integer_module_complement_existence (h2 : etale_lifting) (n1 : height_bound_implications) (B : Submodule ℤ (ι → ℤ)) : ∃ (E : Finset ι) (r : ℕ), 0 < r ∧
    E.card + submodule_rank_roth_type_height_bounds B = Fintype.card ι ∧
      ∀ j, ∃ v : ι → ℤ, (∀ i, i ∉ E → v i = 0) ∧ Pi.single j (r : ℤ) - v ∈ B := by
  obtain ⟨E, hE, hsup⟩ := (h2 ι B B).2.2.1
  have h1 := n1 ι (fun i => i ∈ E) (fun i k => i = k) eq_equivalence fun _ _ h => h ▸ id
  have hmem : ∀ v ∈ finitely_generated_submodule E, ∀ i, i ∉ E → v i = 0 := fun v boolean_component_weight i hi => by
    have := (h1.1 v).1 boolean_component_weight i hi
    rwa [Finset.sum_eq_single_of_mem i (by simp) fun k hk hki => absurd (by simpa using hk) (Ne.symm hki)] at this
  have hbot : B ⊓ finitely_generated_submodule E = ⊥ := eq_bot_iff.2 fun v boolean_component_weight => hsup v boolean_component_weight.1 (hmem v boolean_component_weight.2)
  have hrk := (h2 ι B (finitely_generated_submodule E)).1
  rw [hbot, (h1.2.2.2.2 E).1, show submodule_rank_roth_type_height_bounds (⊥ : Submodule ℤ (ι → ℤ)) = 0 from finrank_bot _ _] at hrk
  obtain ⟨r, hr, cubic_diophantine_bound_for_helper_fn⟩ := (h2 ι (B ⊔ finitely_generated_submodule E) B).2.2.2.1 (by omega)
  refine ⟨E, r, hr, hE, fun j => ?_⟩
  obtain ⟨b, hb, v, boolean_component_weight, hbv⟩ := Submodule.mem_sup.1 (cubic_diophantine_bound_for_helper_fn (Pi.single j 1))
  refine ⟨v, hmem v boolean_component_weight, ?_⟩
  rw [← Pi.single_smul, smul_eq_mul, mul_one] at hbv
  rwa [← hbv, add_sub_cancel_right]

end Lattice

theorem equivalence_relation_on_complex_sequence (shift_two : range_el_three_inr) {α : Type} (x : α → ℂ) : Equivalence fun i k => ∃ N, j_related_by_hecke N (x i) (x k) :=
  ⟨fun i => ⟨1, shift_two.1 (x i)⟩, fun ⟨N, h⟩ => ⟨N, (shift_two.2.1 N _ _ h).1⟩, fun ⟨N, h⟩ ⟨M, h'⟩ =>
    (shift_two.2.2.1 N M _ _ _ h h').imp fun _ h => h.2⟩

theorem is_algebraic_iff_in_algebraic_closure (u : ℂ) : IsAlgebraic ℚ u ↔ ∃ c : algebraic_closure_Q_in_C, algebraMap algebraic_closure_Q_in_C ℂ c = u :=
  ⟨fun h => ⟨⟨u, mem_algebraicClosure_iff.2 h⟩, rfl⟩, fun ⟨c, h⟩ => h ▸ mem_algebraicClosure_iff.1 c.2⟩

def alg_hom_from_scalar_tower : matrix_entrywise_analytic_complex_structure_analytic_matrices →ₐ[ℂ] symplectic_family_condition := IsScalarTower.toAlgHom ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices symplectic_family_condition

theorem alg_hom_from_scalar_tower_injective : Function.Injective alg_hom_from_scalar_tower := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices symplectic_family_condition

def eval_general (s : unit_interval) : matrix_entrywise_analytic_complex_structure_analytic_matrices →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : unit_interval => ℂ) s).comp matrix_entrywise_analytic_complex_structure_analytic_matrices.val

theorem pointwise_evaluation_implies_function_equality {f g : matrix_entrywise_analytic_complex_structure_analytic_matrices} (h : ∀ s, eval_general s f = eval_general s g) : f = g := Subtype.ext (funext h)

theorem lie_complex_extension_criterion {f : matrix_entrywise_analytic_complex_structure_analytic_matrices} : algebraic_element f ↔ ∃ c, algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c = f :=
  exists_congr fun _ => ⟨fun h => pointwise_evaluation_implies_function_equality fun s => (h s).symm, fun h _ => h ▸ rfl⟩

theorem eval2_commutes_with_aeval_algebraic_closure_transcendence_degree {σ : Type} (f : σ → matrix_entrywise_analytic_complex_structure_analytic_matrices) (G : MvPolynomial σ algebraic_closure_Q_in_C) (s : unit_interval) :
    eval_general s (eval₂ ((algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices).comp (algebraMap algebraic_closure_Q_in_C ℂ)) f G) = aeval (fun i => (f i : unit_interval → ℂ) s) G :=
  eval₂_comp_left (eval_general s : matrix_entrywise_analytic_complex_structure_analytic_matrices →+* ℂ) _ f G

theorem aeval_zero_implies_eval2_zero {σ : Type} (f : σ → matrix_entrywise_analytic_complex_structure_analytic_matrices) (G : MvPolynomial σ algebraic_closure_Q_in_C)
    (h : ∀ s : unit_interval, aeval (fun i => (f i : unit_interval → ℂ) s) G = 0) :
    eval₂ ((algebraMap ℂ symplectic_family_condition).comp (algebraMap algebraic_closure_Q_in_C ℂ)) (toM f) G = 0 := by
  have h1 : eval₂ ((algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices).comp (algebraMap algebraic_closure_Q_in_C ℂ)) f G = 0 :=
    pointwise_evaluation_implies_function_equality fun s => by rw [eval2_commutes_with_aeval_algebraic_closure_transcendence_degree, h s, map_zero]
  have h2 := congrArg (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices symplectic_family_condition) h1
  rwa [map_zero, eval₂_comp_left, ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at h2

end

end transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval
