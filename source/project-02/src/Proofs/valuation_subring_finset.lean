import Proofs.valuation_group_divisor

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

theorem valuation_subring_condition_valuation_module_main_theorems.over {t : Ω} {b : ring_hom_data L t} {V : ValuationSubring K} (h : valuation_subring_condition_valuation_module_main_theorems b.1 V) : Over L Ω V := fun c => by
  apply h
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem over_top_valuation_subring : Over L Ω (⊤ : ValuationSubring K) := fun _ => ValuationSubring.mem_top _

theorem finset_nontrivial.mul {S T : Finset F} (h : finset_nontrivial S) (h' : finset_nontrivial T) : finset_nontrivial (S * T) :=
  let ⟨s, hs, h0⟩ := h
  let ⟨s', hs', k_nonneg⟩ := h'
  ⟨s * s', Finset.mul_mem_mul hs hs', mul_ne_zero h0 k_nonneg⟩

theorem finset_one_satisfies_predicate : finset_nontrivial (1 : Finset F) := ⟨1, Finset.one_mem_one, one_ne_zero⟩

theorem finset_pair_satisfies_predicate (u : F) : finset_nontrivial ({1, u} : Finset F) := ⟨1, by simp, one_ne_zero⟩

theorem finset_nontrivial.pow {S : Finset F} (h : finset_nontrivial S) (n : ℕ) : finset_nontrivial (S ^ n) := by
  induction n with
  | zero => simpa using finset_one_satisfies_predicate
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem finset_nontrivial.finprod_2 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, finset_nontrivial (S i)) : finset_nontrivial (∏ i ∈ s, S i) :=
  Finset.prod_induction _ _ (fun _ _ => finset_nontrivial.mul) finset_one_satisfies_predicate h

theorem finset_nontrivial.map_ne_x {S : Finset F} (h : finset_nontrivial S) : (fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, h0⟩

section Mem

variable {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {V : ValuationSubring K}
  {γ γ' : V.ValueGroup} {G G' : Set W} {w : W}

theorem scaled_element_in_module_chart {c : K} {g : W} (hg : g ∈ G) (hc : V.valuation c ≤ γ) : c • g ∈ mem_3 V γ G :=
  AddSubgroup.subset_closure ⟨c, g, hg, hc, rfl⟩

theorem unit_valuation_membership {g : W} (hg : g ∈ G) : g ∈ mem_3 V 1 G := by
  simpa using scaled_element_in_module_chart (V := V) (γ := 1) (c := 1) hg (by simp)

theorem module_le_add_subgroup {H : AddSubgroup W} (h : ∀ c : K, ∀ g ∈ G, V.valuation c ≤ γ → c • g ∈ H) : mem_3 V γ G ≤ H :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨c, g, hg, hc, e⟩ => e ▸ h c g hg hc

theorem module_monotone (h : γ ≤ γ') (hG : G ⊆ G') : mem_3 V γ G ≤ mem_3 V γ' G' :=
  module_le_add_subgroup fun _ _ hg hc => scaled_element_in_module_chart (hG hg) (hc.trans h)

theorem submodule_smul_mem_iff (a : K) (ha : V.valuation a * γ ≤ γ') (h : w ∈ mem_3 V γ G) : a • w ∈ mem_3 V γ' G :=
  module_le_add_subgroup (H := (mem_3 V γ' G).comap (DistribSMul.toAddMonoidHom W a)) (fun c g hg hc => by
    change a • c • g ∈ mem_3 V γ' G
    rw [smul_smul]
    exact scaled_element_in_module_chart hg (by rw [map_mul]; exact (mul_le_mul' le_rfl hc).trans ha)) h

theorem valuation_module_mul_bound (hG : ∀ g ∈ G, g ∈ mem_3 V γ' G') : mem_3 V γ G ≤ mem_3 V (γ * γ') G' :=
  module_le_add_subgroup fun c g hg hc => submodule_smul_mem_iff c (mul_le_mul' hc le_rfl) (hG g hg)

theorem mem_sub_map (f : W →ₗ[K] W') (h : w ∈ mem_3 V γ G) : f w ∈ mem_3 V γ (f '' G) :=
  module_le_add_subgroup (H := (mem_3 V γ (f '' G)).comap f.toAddMonoidHom) (fun c g hg hc => by
    change f (c • g) ∈ mem_3 V γ (f '' G)
    rw [map_smul]
    exact scaled_element_in_module_chart ⟨g, hg, rfl⟩ hc) h

theorem valuation_module_map_surjective (f : W →ₗ[K] W') {z : W'} (h : z ∈ mem_3 V γ (f '' G)) : ∃ w ∈ mem_3 V γ G, f w = z :=
  module_le_add_subgroup (H := (mem_3 V γ G).map f.toAddMonoidHom) (fun c _ hg hc => by
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨c • g, scaled_element_in_module_chart hg hc, by simp⟩) h

theorem basis_image_in_span (h : w ∈ mem_3 V γ G) : w ∈ Submodule.span K G :=
  module_le_add_subgroup (H := (Submodule.span K G).toAddSubgroup) (fun c _ hg _ => Submodule.smul_mem _ c (Submodule.subset_span hg)) h

theorem valuation_coefficient_bound_valuation_module_main_theorems {S : Set K} {a : K} (hS : ∀ s ∈ S, V.valuation s ≤ γ') (h : a ∈ mem_3 V γ S) :
    V.valuation a ≤ γ * γ' := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul' hc (hS g hg)
  | zero => simp
  | add _ _ _ _ h h' => exact V.valuation.map_add_le h h'
  | neg _ _ h => rwa [Valuation.map_neg]

theorem mem_R_iff_zero {G : Finset W} : w ∈ mem_3 V γ (G : Set W) ↔
    ∃ c : W → K, (∀ g ∈ G, V.valuation (c g) ≤ γ) ∧ w = ∑ g ∈ G, c g • g := by
  refine ⟨fun h => ?_, fun ⟨c, hc, e⟩ => e ▸ sum_mem fun g hg => scaled_element_in_module_chart hg (hc g hg)⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    refine ⟨fun z => if z = g then c else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = g <;> simp [h, hc]
    · simp [ite_smul, Finset.mem_coe.mp hg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    exact ⟨c + c', fun g hg => V.valuation.map_add_le (hc g hg) (hc' g hg), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨-c, fun g hg => by simpa using hc g hg, by simp⟩

theorem integral_closure_eq_unit_valuation {G : Finset W} : w ∈ energy_vector G V ↔ w ∈ mem_3 V 1 (G : Set W) := by
  refine ⟨fun h => ?_, fun h => module_le_add_subgroup (H := (energy_vector G V).toAddSubgroup) (fun c g hg hc => ?_) h⟩
  · induction h using Submodule.span_induction with
    | mem g hg => exact unit_valuation_membership hg
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul a _ _ h => exact submodule_smul_mem_iff (a : K) (by simp) h
  · exact (energy_vector G V).smul_mem ⟨c, (V.valuation_le_one_iff c).mp hc⟩ (Submodule.subset_span hg)

theorem valuation_module_mul_algebra {A : Type} [CommRing A] [Algebra K A] {G G' : Set A} {a a' : A} (h : a ∈ mem_3 V γ G)
    (h' : a' ∈ mem_3 V γ' G') : a * a' ∈ mem_3 V (γ * γ') (G * G') := by
  refine module_le_add_subgroup (H := (mem_3 V (γ * γ') (G * G')).comap (AddMonoidHom.mulRight a')) (fun c g hg hc => ?_) h
  change c • g * a' ∈ mem_3 V (γ * γ') (G * G')
  rw [smul_mul_assoc]
  refine submodule_smul_mem_iff c (mul_le_mul' hc le_rfl) (module_monotone le_rfl ?_ (mem_sub_map (LinearMap.mulLeft K g) h'))
  rintro _ ⟨g', hg', rfl⟩
  exact Set.mul_mem_mul hg hg'

end Mem

variable [Algebra F K]

theorem finset_nontrivial.sub_of_unit {S : Finset F} (h : finset_nontrivial S) : (algebraMap F K ∘ fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, by simpa using h0⟩

theorem valuation_list_nil_zero : list_norm_sum K ([] : List F) = 0 := rfl

theorem valuation_list_cons (u : F) (l : List F) : list_norm_sum K (u :: l) = norm_of_finset K {1, u} + list_norm_sum K l := rfl

theorem valuation_list_append (l l' : List F) : list_norm_sum K (l ++ l') = list_norm_sum K l + list_norm_sum K l' := by simp [list_norm_sum]

theorem mono_additive {σ : Type} [Fintype σ] (M : σ → lattice_integral_closure K) (α β : σ →₀ ℕ) : mono M (α + β) = mono M α + mono M β := by
  simp [mono, add_smul, Finset.sum_add_distrib]

theorem mono_single {σ : Type} [Fintype σ] (M : σ → lattice_integral_closure K) (i : σ) : mono M (Finsupp.single i 1) = M i := by
  simp [mono, Finsupp.single_apply, ite_smul]

theorem mono_shift {σ : Type} [Fintype σ] (M : σ → lattice_integral_closure K) (E : lattice_integral_closure K) (α : σ →₀ ℕ) :
    mono (fun i => M i + E) α = mono M α + ((∑ i, α i : ℕ) : ℚ) • E := by
  simp [mono, Finset.sum_add_distrib, Finset.sum_smul]

variable {t : Ω} {x : K} {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ}

theorem valuation_nonneg_on_bounded_set (hB : bilinear_form_axioms L t x B) {S : Finset F} (h : finset_nontrivial S) {D : lattice_integral_closure K} (hD : algebraic_independence_bounding L Ω D) : 0 ≤ B (norm_of_finset K S) D := by
  obtain ⟨T, -, e⟩ := as_finsupp_single (h.sub_of_unit (K := K))
  rw [norm_of_finset, e]
  exact hB.effective_hilbert_nullstellensatz_char_zero_reduction_valuation T D hD

variable [IsAlgClosed K]

theorem valuation_of_integral_closure_eq_sup {S : Finset F} (h : finset_nontrivial S) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V = S.sup fun s => V.valuation (algebraMap F K s) := by
  rw [norm_of_finset, valuation_of_support_divisor h.sub_of_unit]
  exact Finset.sup_attach S fun s => V.valuation (algebraMap F K s)

theorem valuation_of_element_le_integral_closure {S : Finset F} (h : finset_nontrivial S) (V : ValuationSubring K) {s : F} (hs : s ∈ S) :
    V.valuation (algebraMap F K s) ≤ weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V :=
  valuation_of_integral_closure_eq_sup h V ▸ Finset.le_sup (f := fun s => V.valuation (algebraMap F K s)) hs

theorem valuation_of_integral_closure_attained {S : Finset F} (h : finset_nontrivial S) (V : ValuationSubring K) :
    ∃ s ∈ S, V.valuation (algebraMap F K s) = weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S ⟨_, h.choose_spec.1⟩ fun s => V.valuation (algebraMap F K s)
  exact ⟨s, hs, by rw [valuation_of_integral_closure_eq_sup h, e]⟩

theorem valuation_of_integral_closure_pair (u : F) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K {1, u}) V = max 1 (V.valuation (algebraMap F K u)) := by
  simp [valuation_of_integral_closure_eq_sup (finset_pair_satisfies_predicate u)]

theorem valuation_of_integral_closure_singleton_omega (t : Ω) (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (ef K t) V = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [ef, valuation_of_support_divisor (Function.ne_iff.mpr ⟨0, by simp⟩)]
  simp [Fin.univ_succ]

theorem valuation_of_integral_closure_trivial (V : ValuationSubring K) : weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (1 : Finset F)) V = 1 := by
  obtain ⟨s, hs, e⟩ := valuation_of_integral_closure_attained (K := K) (finset_one_satisfies_predicate (F := F)) V
  rw [← e, Finset.mem_one.mp hs]; simp

theorem valuation_of_integral_closure_mul {S T : Finset F} (h : finset_nontrivial S) (h' : finset_nontrivial T) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (S * T)) V = weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V * weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K T) V := by
  apply le_antisymm
  · obtain ⟨s, hs, e⟩ := valuation_of_integral_closure_attained (K := K) (h.mul h') V
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
    rw [← e, map_mul, map_mul]
    exact mul_le_mul' (valuation_of_element_le_integral_closure h V ha) (valuation_of_element_le_integral_closure h' V hb)
  · obtain ⟨a, ha, e⟩ := valuation_of_integral_closure_attained (K := K) h V
    obtain ⟨b, hb, e'⟩ := valuation_of_integral_closure_attained (K := K) h' V
    rw [← e, ← e', ← map_mul, ← map_mul]
    exact valuation_of_element_le_integral_closure (h.mul h') V (Finset.mul_mem_mul ha hb)

theorem valuation_of_integral_closure_pow {S : Finset F} (h : finset_nontrivial S) (n : ℕ) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (S ^ n)) V = weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V ^ n := by
  induction n with
  | zero => simp [valuation_of_integral_closure_trivial]
  | succ n ih => rw [pow_succ, valuation_of_integral_closure_mul (h.pow n) h, ih, pow_succ]

theorem valuation_of_integral_closure_finprod {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, finset_nontrivial (S i)) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (∏ i ∈ s, S i)) V = ∏ i ∈ s, weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (S i)) V := by
  induction s using Finset.induction_on with
  | empty => simp [valuation_of_integral_closure_trivial]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, finset_nontrivial (S j) := fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, valuation_of_integral_closure_mul (h i (by simp)) (finset_nontrivial.finprod_2 s h'), ih h']

theorem equiv_mono {J : Type} [Fintype J] {S : J → Finset F} (h : ∀ j, finset_nontrivial (S j)) (α : J →₀ ℕ) :
    equivalent_characters L Ω (mono (fun j => norm_of_finset K (S j)) α) (norm_of_finset K (∏ j, S j ^ α j)) := fun V _ => by
  rw [valuation_mono_divisor, valuation_of_integral_closure_finprod _ fun j _ => (h j).pow _]
  exact Finset.prod_congr rfl fun j _ => (valuation_of_integral_closure_pow (h j) _ V).symm

theorem integral_closure_is_integral_valuation_module_main_theorems {S : Finset F} (h : finset_nontrivial S) : algebraic_independence_bounding L Ω (norm_of_finset K S) :=
  let ⟨s, hs, h0⟩ := h
  bounded_iff_exists_valuation_bound.mpr ⟨algebraMap F K s, by simpa using h0, fun V _ => valuation_of_element_le_integral_closure h V hs⟩

theorem list_has_integral_closure_finset (l : List F) : ∃ S : Finset F, finset_nontrivial S ∧ equivalent_characters L Ω (list_norm_sum K l) (norm_of_finset K S) := by
  induction l with
  | nil => exact ⟨1, finset_one_satisfies_predicate, fun V _ => by rw [valuation_list_nil_zero, divisor_valuation_zero, valuation_of_integral_closure_trivial]⟩
  | cons u l ih =>
    obtain ⟨S, h, e⟩ := ih
    exact ⟨{1, u} * S, (finset_pair_satisfies_predicate u).mul h, fun V hV => by rw [valuation_list_cons, S_bound_add_le_shift, valuation_of_integral_closure_mul (finset_pair_satisfies_predicate u) h, e V hV]⟩

omit [IsAlgClosed K] in
theorem norm_decomposition.congr {N N' : lattice_integral_closure K} (h : norm_decomposition L Ω F N) (e : equivalent_characters L Ω N' N) : norm_decomposition L Ω F N' :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨S, T, a, b, fun V hV => (e V hV).trans (c V hV)⟩

theorem integral_closure_is_integral_element {S : Finset F} (h : finset_nontrivial S) : norm_decomposition L Ω F (norm_of_finset K S) :=
  ⟨S, 1, h, finset_one_satisfies_predicate, fun V _ => by rw [valuation_sub_div, valuation_of_integral_closure_trivial, div_one]⟩

omit [IsAlgClosed K] in
theorem zero_is_integral_element : norm_decomposition L Ω F (0 : lattice_integral_closure K) := ⟨1, 1, finset_one_satisfies_predicate, finset_one_satisfies_predicate, fun V _ => by rw [sub_self]⟩

theorem norm_decomposition.add {N N' : lattice_integral_closure K} (h : norm_decomposition L Ω F N) (h' : norm_decomposition L Ω F N') : norm_decomposition L Ω F (N + N') :=
  let ⟨S, T, a, b, c⟩ := h
  let ⟨S', T', a', b', c'⟩ := h'
  ⟨S * S', T * T', a.mul a', b.mul b', fun V hV => by
    rw [S_bound_add_le_shift, c V hV, c' V hV, valuation_sub_div, valuation_sub_div, valuation_sub_div, valuation_of_integral_closure_mul a a', valuation_of_integral_closure_mul b b', div_mul_div_comm]⟩

theorem norm_decomposition.neg_mem_2 {N : lattice_integral_closure K} (h : norm_decomposition L Ω F N) : norm_decomposition L Ω F (-N) :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨T, S, b, a, fun V hV => by rw [divisor_valuation_neg, c V hV, valuation_sub_div, valuation_sub_div, inv_div]⟩

theorem norm_decomposition.sub_2 {N N' : lattice_integral_closure K} (h : norm_decomposition L Ω F N) (h' : norm_decomposition L Ω F N') : norm_decomposition L Ω F (N - N') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg_mem_2

theorem norm_decomposition.nat_smul {N : lattice_integral_closure K} (h : norm_decomposition L Ω F N) (n : ℕ) : norm_decomposition L Ω F ((n : ℚ) • N) := by
  induction n with
  | zero => simpa using zero_is_integral_element
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem norm_decomposition.mono {σ : Type} [Fintype σ] {M : σ → lattice_integral_closure K} (h : ∀ i, norm_decomposition L Ω F (M i)) (α : σ →₀ ℕ) :
    norm_decomposition L Ω F (mono M α) :=
  Finset.sum_induction _ _ (fun _ _ => norm_decomposition.add) zero_is_integral_element fun i _ => (h i).nat_smul _

theorem integral_of_list (l : List F) : norm_decomposition L Ω F (list_norm_sum K l) :=
  let ⟨_, h, e⟩ := list_has_integral_closure_finset (L := L) (Ω := Ω) (K := K) l
  (integral_closure_is_integral_element h).congr e

theorem integral_of_list_alt (l : List F) : algebraic_independence_bounding L Ω (list_norm_sum K l) :=
  let ⟨_, h, e⟩ := list_has_integral_closure_finset (L := L) (Ω := Ω) (K := K) l
  e.valuation_eventually_max.equivalence_implies_property_transfer (integral_closure_is_integral_valuation_module_main_theorems h)

variable [Algebra Ω F] [IsScalarTower Ω F K] {y : F}

omit [IsAlgClosed K] in
theorem algebraic_over_omega (hx : transcendental_extension_setup Ω x) (hy : algebraMap F K y = x) : list_not_in_image Ω [y] := fun u hu c e => by
  rw [List.mem_singleton.mp hu] at e
  apply hx.trans
  rw [← hy, e, ← IsScalarTower.algebraMap_apply]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed K] in
theorem finrank_ge_one [alg_closed_char_zero_with_transcendental_ext Ω F] (hc : conjecture_bundle_reduced_basis_valuation) (hx : transcendental_extension_setup Ω x) (hy : algebraMap F K y = x) :
    (1 : ℝ) ≤ finrank Ω⟮y⟯ F := by
  have := (hc.derivation_negativity_degree Ω F y (algebraic_over_omega hx hy y (by simp))).1
  exact_mod_cast Module.finrank_pos

omit [IsAlgClosed K] in
theorem norm_is_integral_smooth (N : lattice_integral_closure K) : ring_like_structure_on_relation Ω (line_chart F N) := fun V =>
  ⟨by simp [line_chart], fun a ha b hb => by simpa [line_chart] using V.valuation.map_add_le ha hb, fun c hc a ha => by
    simp only [line_chart, Set.mem_setOf_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)).trans ha⟩

omit [IsScalarTower Ω F K] in
theorem norm_add_decomposition (N : lattice_integral_closure K) : geometric_data L Ω F (fun D => line_chart F (N + D)) fun _ : Unit => N where
  T_r_determine_point D D' h V hV := by simp only [line_chart, S_bound_add_le_shift, h V hV]
  down D u V φ h h' := by
    simp only [line_chart, Set.mem_setOf_eq, ← add_assoc, S_bound_add_le_shift (N + D), valuation_of_integral_closure_pair, smul_eq_mul, map_mul] at h h' ⊢
    rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
    · rwa [max_eq_left hu, mul_one] at h
    · rw [max_eq_right hu, mul_comm] at h'
      exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hu)
  up D u V φ h ψ h' := by
    simp only [line_chart, Set.mem_setOf_eq, ← add_assoc, S_bound_add_le_shift (N + D), valuation_of_integral_closure_pair, smul_eq_mul, map_add] at h h' ⊢
    refine V.valuation.map_add_le (h.trans (le_mul_of_one_le_right' (le_max_left _ _))) ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul' h' (le_max_right _ _)
  adjusted_value := ⟨inferInstance, fun _ => LinearMap.id, fun _ _ _ _ h => ⟨fun h => h (), fun _ _ => h⟩⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
