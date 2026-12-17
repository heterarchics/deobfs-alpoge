module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace prop_lift_preservation_f

def exists_nz_mul_mem {K : Type*} [Field K] (S T : Subring K) (z : K) : Prop := ∃ b ∈ S, b ≠ 0 ∧ b * z ∈ T

section exists_nz_mul_mem
variable {K : Type*} [Field K] {S T : Subring K}

theorem exists_nz_mul_mem.maps_to_self {z : K} (h : z ∈ T) : exists_nz_mul_mem S T z :=
  ⟨1, S.one_mem, one_ne_zero, by simpa using h⟩

theorem exists_nz_mul_mem.mono {S' T' : Subring K} (hS : S ≤ S') (hT : T ≤ T') {z : K} (h : exists_nz_mul_mem S T z) :
    exists_nz_mul_mem S' T' z := by
  obtain ⟨b, hb, corollary_Q, hbz⟩ := h
  exact ⟨b, hS hb, corollary_Q, hT hbz⟩

theorem exists_nz_mul_mem.add (hST : S ≤ T) {z w : K} (hz : exists_nz_mul_mem S T z) (hw : exists_nz_mul_mem S T w) :
    exists_nz_mul_mem S T (z + w) := by
  obtain ⟨b, hb, corollary_Q, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_aeval_eq_submodule⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero corollary_Q hc0, ?_⟩
  have e : b * c * (z + w) = c * (b * z) + b * (c * w) := by ring
  rw [e]
  exact T.add_mem (T.mul_mem (hST hc) hbz) (T.mul_mem (hST hb) h_aeval_eq_submodule)

theorem exists_nz_mul_mem.mul {z w : K} (hz : exists_nz_mul_mem S T z) (hw : exists_nz_mul_mem S T w) :
    exists_nz_mul_mem S T (z * w) := by
  obtain ⟨b, hb, corollary_Q, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_aeval_eq_submodule⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero corollary_Q hc0, ?_⟩
  have e : b * c * (z * w) = (b * z) * (c * w) := by ring
  rw [e]
  exact T.mul_mem hbz h_aeval_eq_submodule

theorem exists_nz_mul_mem.mem_inv_x {z : K} (hz : exists_nz_mul_mem S S z) : exists_nz_mul_mem S S z⁻¹ := by
  obtain ⟨b, hb, corollary_Q, hbz⟩ := hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact exists_nz_mul_mem.maps_to_self (by simp)
  · refine ⟨b * z, hbz, mul_ne_zero corollary_Q h0, ?_⟩
    rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem exists_nz_mul_mem.exists_nz_mul_mem_finset (hST : S ≤ T) {ι : Type*} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, exists_nz_mul_mem S T (g i)) : ∃ b ∈ S, b ≠ 0 ∧ ∀ i ∈ s, b * g i ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, corollary_Q, hbs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hc0, hcj⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨c * b, S.mul_mem hc hb, mul_ne_zero hc0 corollary_Q, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm c b, mul_assoc]
      exact T.mul_mem (hST hb) hcj
    · rw [mul_assoc]
      exact T.mul_mem (hST hc) (hbs i hi)

end exists_nz_mul_mem

section Indep
variable {f : lie_adjoint_and_bilinear_forms}

theorem comp_eq_zero_imp_eq_zero (hd : 1 ≤ f.natDegree) {a : lie_adjoint_and_bilinear_forms} (h : a.comp f = 0) : a = 0 := by
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact h
  · have := congrArg natDegree h
    rw [natDegree_C] at this
    omega

theorem monic_comp_linear_indep (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : Fin f.natDegree → lie_adjoint_and_bilinear_forms)
    (h : ∑ j, (a j).comp f * X ^ (j : ℕ) = 0) : ∀ j, a j = 0 := by
  classical
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hs : (Finset.univ.filter (fun j => a j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := kernel_nonzero
    exact ⟨j, by simp [hj]⟩
  obtain ⟨ring_int_embedding, hj0, hmax⟩ := (Finset.univ.filter (fun j => a j ≠ 0)).exists_max_image
    (fun j => (a j).natDegree * f.natDegree + j) hs
  have h_norm_quotient : a ring_int_embedding ≠ 0 := (Finset.mem_filter.1 hj0).2
  have total_coeff_degree : ∀ j, a j ≠ 0 →
      ((a j).comp f * X ^ (j : ℕ)).natDegree = (a j).natDegree * f.natDegree + j := by
    intro j hj
    have hc : (a j).comp f ≠ 0 := fun h' => hj (comp_eq_zero_imp_eq_zero hd h')
    rw [natDegree_mul_X_pow _ hc, natDegree_comp]
  have infimum_related_value : ∀ (n : ℕ) (j : Fin f.natDegree), (n * f.natDegree + j) % f.natDegree = j := by
    intro n j
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have key := congrArg (fun p => p.coeff ((a ring_int_embedding).natDegree * f.natDegree + ring_int_embedding)) h
  simp only [finsetSum_coeff, coeff_zero] at key
  rw [Finset.sum_eq_single ring_int_embedding] at key
  · rw [coeff_mul_X_pow, ← natDegree_comp] at key
    have hlc : ((a ring_int_embedding).comp f).leadingCoeff = (a ring_int_embedding).leadingCoeff := by
      rw [leadingCoeff_comp (by omega), hf.leadingCoeff, one_pow, mul_one]
    have h0 : (a ring_int_embedding).leadingCoeff = 0 := by rw [← hlc]; exact key
    exact h_norm_quotient (leadingCoeff_eq_zero.1 h0)
  · intro j _ hj
    by_cases haj : a j = 0
    · simp [haj]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [total_coeff_degree j haj]
      have h1 := hmax j (by simp [haj])
      have h2 : (a j).natDegree * f.natDegree + j ≠ (a ring_int_embedding).natDegree * f.natDegree + ring_int_embedding := by
        intro heq
        apply hj
        ext
        have := congrArg (· % f.natDegree) heq
        simp only [infimum_related_value] at this
        exact this
      omega
  · simp

end Indep

section Setup
variable (f : lie_adjoint_and_bilinear_forms)

def range_comp_through_C : Subring E := ((algebraMap lie_adjoint_and_bilinear_forms E).comp ((compRingHom f).comp (mapRingHom C))).range

def range_comp_f : Subring E := ((algebraMap lie_adjoint_and_bilinear_forms E).comp (compRingHom f)).range

def range_algebra_map : Subring E := (algebraMap lie_adjoint_and_bilinear_forms E).range

theorem range_comp_le_range_f : range_comp_through_C f ≤ range_comp_f f := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.map C, rfl⟩

theorem range_f_le_range_g : range_comp_f f ≤ range_algebra_map := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.comp f, rfl⟩

theorem range_g_le_range_g : range_comp_through_C f ≤ range_algebra_map :=
  (range_comp_le_range_f f).trans (range_f_le_range_g f)

theorem algebra_map_C_C_eq_algebra_map (q : ℚ) : algebraMap lie_adjoint_and_bilinear_forms E (C (C q)) = algebraMap ℚ E q := by
  exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap lie_adjoint_and_bilinear_forms E).comp ((C : ℚ[X] →+* lie_adjoint_and_bilinear_forms).comp C))
    (algebraMap ℚ E)) q

theorem mem_range_implies_mem_adjoin {z : E} (hz : z ∈ range_comp_through_C f) : z ∈ ℚ⟮ι f⟯ := by
  obtain ⟨r, rfl⟩ := hz
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    simp only [RingHom.comp_apply, coe_mapRingHom, map_monomial, coe_compRingHom, monomial_comp,
      map_mul, map_pow]
    refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self ℚ (ι f)) n)
    rw [algebra_map_C_C_eq_algebra_map]
    exact IntermediateField.algebraMap_mem _ q

theorem mem_adjoin_implies_algebraic {z : E} (hz : z ∈ ℚ⟮ι f⟯) : exists_nz_mul_mem (range_comp_through_C f) (range_comp_through_C f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact exists_nz_mul_mem.maps_to_self ⟨X, by simp [ι]⟩
  | algebraMap q => exact exists_nz_mul_mem.maps_to_self ⟨C q, by simp [algebra_map_C_C_eq_algebra_map]⟩
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.mem_inv_x
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem adjoin_CX_algebraic_over_range_f {z : E} (hz : z ∈ IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    exists_nz_mul_mem (range_comp_f f) (range_comp_f f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact exists_nz_mul_mem.maps_to_self ⟨C X, by simp [ι]⟩
  | algebraMap q =>
    exact (mem_adjoin_implies_algebraic f q.2).mono (range_comp_le_range_f f) (range_comp_le_range_f f)
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.mem_inv_x
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem adjoin_CX_X_algebraic {z : E} (hz : z ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X}) :
    exists_nz_mul_mem (range_comp_through_C f) range_algebra_map z := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact exists_nz_mul_mem.maps_to_self ⟨C X, rfl⟩
    · exact exists_nz_mul_mem.maps_to_self ⟨X, rfl⟩
  | algebraMap q => exact (mem_adjoin_implies_algebraic f q.2).mono le_rfl (range_g_le_range_g f)
  | add _ _ _ _ h1 h2 => exact h1.add (range_g_le_range_g f) h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem algebra_map_C_mem_adjoin (h : ℚ[X]) : algebraMap lie_adjoint_and_bilinear_forms E (C h) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    have hx : algebraMap lie_adjoint_and_bilinear_forms E (C X) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem hx n)
    have hq : algebraMap ℚ E q ∈ ℚ⟮ι f⟯ := IntermediateField.algebraMap_mem _ q
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (⟨_, hq⟩ : ℚ⟮ι f⟯)
    rw [IntermediateField.algebraMap_apply] at this
    rw [algebra_map_C_C_eq_algebra_map]
    exact this

end Setup

section Main
variable {f : lie_adjoint_and_bilinear_forms}

theorem eval2_comp_C_eq (a : lie_adjoint_and_bilinear_forms) : a.eval₂ ((algebraMap lie_adjoint_and_bilinear_forms E).comp C) (ι X) = ι a := by
  rw [ι, ι, ← hom_eval₂, eval₂_C_X]

theorem map_sub_C_monic {B : Type*} [CommRing B] [Nontrivial B] (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (ψ : ℚ[X] →+* B) (τ : B) :
    (f.map ψ - C τ).Monic ∧ (f.map ψ - C τ).natDegree = f.natDegree := by
  refine ⟨(hf.map ψ).sub_of_left ?_, by rw [natDegree_sub_C, hf.natDegree_map]⟩
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree (hf.map ψ).ne_zero, hf.natDegree_map]
  exact_mod_cast hd

theorem X_is_integral (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (ι X) := by
  let A := Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}
  let ψ : ℚ[X] →+* A := ((algebraMap lie_adjoint_and_bilinear_forms E).comp C).codRestrict A (fun h => algebra_map_C_mem_adjoin f h)
  have ht : ι f ∈ A := Subalgebra.algebraMap_mem A (⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩ : ℚ⟮ι f⟯)
  refine ⟨f.map ψ - C ⟨ι f, ht⟩, (map_sub_C_monic hf hd ψ _).1, ?_⟩
  rw [eval₂_sub, eval₂_C, eval₂_map]
  have e : (algebraMap A E).comp ψ = (algebraMap lie_adjoint_and_bilinear_forms E).comp C := RingHom.ext fun _ => rfl
  rw [e, eval2_comp_C_eq, sub_eq_zero]
  rfl

theorem CX_transcendental (hd : 1 ≤ f.natDegree) : Transcendental (ℚ⟮ι f⟯) (ι (C X)) := by
  classical
  rintro ⟨G, h_min_spec, hG⟩
  have hden : ∀ n ∈ Finset.range (G.natDegree + 1),
      exists_nz_mul_mem (range_comp_through_C f) (range_comp_through_C f) (G.coeff n : E) :=
    fun n _ => mem_adjoin_implies_algebraic f (G.coeff n).2
  obtain ⟨b, hb, corollary_Q, hbG⟩ := exists_nz_mul_mem.exists_nz_mul_mem_finset le_rfl _ _ hden
  choose! r hr using fun n hn => RingHom.mem_range.1 (hbG n hn)
  let B : lie_adjoint_and_bilinear_forms := ∑ n ∈ Finset.range (G.natDegree + 1), (r n).map C * C (X ^ n)
  have hB : algebraMap lie_adjoint_and_bilinear_forms E (B.comp f) = 0 := by
    have e1 : b * aeval (ι (C X)) G = 0 := by rw [hG, mul_zero]
    rw [aeval_eq_sum_range, Finset.mul_sum] at e1
    rw [← e1, ← coe_compRingHom_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [coe_compRingHom_apply, mul_comp, C_comp, map_mul, Algebra.smul_def, ← mul_assoc]
    congr 1
    · exact hr n hn
    · rw [C_pow, map_pow]
      rfl
  have hB0 : B = 0 := comp_eq_zero_imp_eq_zero hd ((map_eq_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).1 hB)
  apply h_min_spec
  refine Polynomial.ext fun n => ?_
  rw [coeff_zero]
  by_cases hn : n ∈ Finset.range (G.natDegree + 1)
  · have hr0 : r n = 0 := by
      ext m
      have := congrArg (fun p : lie_adjoint_and_bilinear_forms => (p.coeff m).coeff n) hB0
      simp only [B, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
      simpa [coeff_C_mul, coeff_X_pow, hn] using this
    have := hr n hn
    rw [hr0, map_zero, eq_comm, mul_eq_zero] at this
    exact_mod_cast this.resolve_left corollary_Q
  · exact coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)

end Main

section auxiliary_vanishing_and_main_results
variable {f : lie_adjoint_and_bilinear_forms}

abbrev K_def (f : lie_adjoint_and_bilinear_forms) : IntermediateField (ℚ⟮ι f⟯) E :=
  IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}

def ring_hom_to_K (f : lie_adjoint_and_bilinear_forms) : ℚ[X] →+* K_def f := ((algebraMap lie_adjoint_and_bilinear_forms E).comp C).codRestrict (K_def f)
  (fun h => IntermediateField.algebra_adjoin_le_adjoin _ _ (algebra_map_C_mem_adjoin f h))

theorem f_mem_K : ι f ∈ K_def f :=
  (K_def f).algebraMap_mem ⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩

def g_def (f : lie_adjoint_and_bilinear_forms) : (K_def f)[X] := f.map (ring_hom_to_K f) - C ⟨ι f, f_mem_K⟩

theorem aeval_minpoly_eq_zero : aeval (ι X) (g_def f) = 0 := by
  rw [g_def, map_sub, aeval_C, aeval_def, eval₂_map]
  have e : (algebraMap (K_def f) E).comp (ring_hom_to_K f) = (algebraMap lie_adjoint_and_bilinear_forms E).comp C :=
    RingHom.ext fun _ => rfl
  rw [e, eval2_comp_C_eq, sub_eq_zero]
  rfl

theorem is_integral_of_monic (hf : f.Monic) (hd : 1 ≤ f.natDegree) : IsIntegral (K_def f) (ι X) :=
  ⟨g_def f, (map_sub_C_monic hf hd _ _).1, aeval_minpoly_eq_zero⟩

theorem minpoly_eq_monic_image (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    minpoly (K_def f) (ι X) = g_def f := by
  classical
  obtain ⟨hm, total_coeff_degree⟩ := map_sub_C_monic hf hd (ring_hom_to_K f) ⟨ι f, f_mem_K⟩
  have hint := is_integral_of_monic hf hd
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd _ _ aeval_minpoly_eq_zero) ?_).symm
  rw [total_coeff_degree]
  by_contra hlt
  push Not at hlt
  set m := minpoly (K_def f) (ι X) with m_def
  have hden : ∀ j ∈ Finset.range f.natDegree,
      exists_nz_mul_mem (range_comp_f f) (range_comp_f f) (m.coeff j : E) :=
    fun j _ => adjoin_CX_algebraic_over_range_f f (m.coeff j).2
  obtain ⟨b, hb, corollary_Q, main_result_assembled_ultrametric_germ_davenport⟩ := exists_nz_mul_mem.exists_nz_mul_mem_finset le_rfl _ _ hden
  choose! a ha using fun j hj => RingHom.mem_range.1 (main_result_assembled_ultrametric_germ_davenport j hj)
  have hsum : ∑ j : Fin f.natDegree, (a j).comp f * X ^ (j : ℕ) = 0 := by
    apply IsFractionRing.injective lie_adjoint_and_bilinear_forms E
    rw [map_zero, map_sum]
    have e1 : b * aeval (ι X) m = 0 := by rw [m_def, minpoly.aeval, mul_zero]
    rw [aeval_eq_sum_range' hlt, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, ← mul_assoc]
    congr 1
    exact ha j (Finset.mem_range.2 j.isLt)
  have h0 := monic_comp_linear_indep hf hd (fun j => a j) hsum ⟨m.natDegree, hlt⟩
  have := ha m.natDegree (Finset.mem_range.2 hlt)
  simp only [h0, map_zero] at this
  rw [coeff_natDegree, (minpoly.monic hint).leadingCoeff] at this
  simp only [OneMemClass.coe_one, mul_one] at this
  exact corollary_Q this.symm

theorem adjoin_singleton_eq_top_x (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Algebra.adjoin (K_def f) {ι X} = ⊤ := by
  have hmem : ∀ a : lie_adjoint_and_bilinear_forms, algebraMap lie_adjoint_and_bilinear_forms E a ∈ IntermediateField.adjoin (K_def f) {ι X} := by
    intro a
    apply IntermediateField.algebra_adjoin_le_adjoin
    have e : aeval (ι X) (a.map (ring_hom_to_K f)) = algebraMap lie_adjoint_and_bilinear_forms E a := by
      rw [aeval_def, eval₂_map]
      exact eval2_comp_C_eq a
    rw [← e]
    exact aeval_mem_adjoin_singleton _ _
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (is_integral_of_monic hf hd).isAlgebraic, eq_top_iff]
  intro z _
  rw [IntermediateField.mem_toSubalgebra]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := lie_adjoint_and_bilinear_forms) z
  exact div_mem (hmem a) (hmem b)

def power_basis_construction (hf : f.Monic) (hd : 1 ≤ f.natDegree) : PowerBasis (K_def f) E :=
  (Algebra.adjoin.powerBasis (is_integral_of_monic hf hd)).map
    ((Subalgebra.equivOfEq _ _ (adjoin_singleton_eq_top_x hf hd)).trans Subalgebra.topEquiv)

theorem power_basis_gen_eq_integrality_and_valuation_conditions (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    (power_basis_construction hf hd).gen = ι X := by
  simp [power_basis_construction]

theorem finrank_eq_nat_degree (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Module.finrank (K_def f) E = f.natDegree := by
  rw [(power_basis_construction hf hd).finrank, ← (power_basis_construction hf hd).natDegree_minpoly,
    power_basis_gen_eq_integrality_and_valuation_conditions, minpoly_eq_monic_image hf hd]
  exact (map_sub_C_monic hf hd _ _).2

end auxiliary_vanishing_and_main_results

end prop_lift_preservation_f
end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
