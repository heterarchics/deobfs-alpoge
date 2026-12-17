module
public import Proofs.galois_filtration_extension
public import Proofs.sieve_density_frobenius
public import Proofs.unramified_frobenius_count
public import Proofs.embeddings_frobenius_kernel

@[expose] public section

open scoped BigOperators NumberField
noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.prime_splitting_finiteness
open additive_combinatorics_sieve.Field entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L]

theorem card_ring_hom_onto_residue_field (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P) :
    Nat.card (𝓞 L →+* algebraic_closure_zmod P) = Module.finrank ℚ L := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact additive_combinatorics_sieve.Field.card_all_embeddings_equals_degree (L := L) (P : ℕ) hP

theorem finite_ring_hom_onto_residue_field (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P) : Finite (𝓞 L →+* algebraic_closure_zmod P) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_ring_hom_onto_residue_field P hP]
  exact (Module.finrank_pos (R := ℚ) (M := L)).ne'

theorem finiteness_of_primes_in_finite_set (S : Finset Nat.Primes) : {p : place_type_measure_minkowski_constructions L | p.1.P ∈ S}.Finite := by
  haveI : ∀ P : {P : Nat.Primes // P ∈ S ∧ good_function_structure_probabilistic_independence_bounds L P}, Finite (𝓞 L →+* algebraic_closure_zmod P.1) :=
    fun P => finite_ring_hom_onto_residue_field P.1 P.2.2
  haveI : Finite {P : Nat.Primes // P ∈ S ∧ good_function_structure_probabilistic_independence_bounds L P} :=
    ((S.finite_toSet).subset fun P hP => hP.1).to_subtype
  refine (Set.finite_range (fun x : (Σ P : {P : Nat.Primes // P ∈ S ∧ good_function_structure_probabilistic_independence_bounds L P}, (𝓞 L →+* algebraic_closure_zmod P.1)) =>
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : place_type_measure_minkowski_constructions L))).subset ?_
  rintro ⟨⟨P, ι⟩, hg⟩ hP
  exact ⟨⟨⟨P, hP, hg⟩, ι⟩, rfl⟩

theorem prime_splitting_count_via_predicate (T : Finset (place_type_measure_minkowski_constructions L)) (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P)
    (R : (𝓞 L →+* algebraic_closure_zmod P) → Prop) (hT : ∀ ι, (⟨⟨P, ι⟩, hP⟩ : place_type_measure_minkowski_constructions L) ∈ T ↔ R ι) :
    (T.filter (fun p => p.1.P = P)).card = Nat.card {ι // R ι} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun ι => (⟨⟨⟨P, ι.1⟩, hP⟩, Finset.mem_filter.2 ⟨(hT ι.1).2 ι.2, rfl⟩⟩ :
      (T.filter (fun p => p.1.P = P) : Set (place_type_measure_minkowski_constructions L)))) ⟨?_, ?_⟩
  · intro a b h
    have h1 := congrArg (fun p : place_type_measure_minkowski_constructions L => p.1) (Subtype.ext_iff.1 h)
    exact Subtype.ext (eq_of_heq (Pair.mk.inj h1).2)
  · rintro ⟨⟨⟨P', ι⟩, hg⟩, hm⟩
    obtain ⟨h_applied_8, h_closed_ball_prop⟩ := Finset.mem_filter.1 hm
    change P' = P at h_closed_ball_prop
    subst h_closed_ball_prop
    exact ⟨⟨ι, (hT ι).1 h_applied_8⟩, rfl⟩

theorem no_primes_above_conductor_filter (T : Finset (place_type_measure_minkowski_constructions L)) (P : Nat.Primes) (hP : ¬ good_function_structure_probabilistic_independence_bounds L P) :
    (T.filter (fun p => p.1.P = P)).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => hP (hp ▸ p.2))

end additive_combinatorics_sieve.Field.field_galois_approximation.prime_splitting_finiteness

namespace additive_combinatorics_sieve.Field.field_galois_approximation
open additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.prime_splitting_finiteness entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def frobenius_twist_primes_finset (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) : Finset (place_type_measure_minkowski_constructions L) :=
  if h : {p : place_type_measure_minkowski_constructions L | p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)}.Finite then h.toFinset else ∅

open Classical in
def primes_in_set_finset (S : Finset Nat.Primes) : Finset (place_type_measure_minkowski_constructions L) :=
  if h : {p : place_type_measure_minkowski_constructions L | p.1.P ∈ S}.Finite then h.toFinset else ∅

theorem mem_frobenius_twist_primes_finset_iff (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (p : place_type_measure_minkowski_constructions L) :
    p ∈ frobenius_twist_primes_finset σ S ↔ p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ) := by
  unfold frobenius_twist_primes_finset
  rw [dif_pos ((finiteness_of_primes_in_finite_set S).subset fun q hq => hq.1), Set.Finite.mem_toFinset]
  rfl

theorem mem_primes_in_set_finset_iff (S : Finset Nat.Primes) (p : place_type_measure_minkowski_constructions L) : p ∈ primes_in_set_finset S ↔ p.1.P ∈ S := by
  unfold primes_in_set_finset
  rw [dif_pos (finiteness_of_primes_in_finite_set S), Set.Finite.mem_toFinset]
  rfl

theorem sum_log_primes_frobenius_twist (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobenius_twist_primes_finset σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, arith_frob_density L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := frobenius_twist_primes_finset σ S) (t := S) (g := fun p : place_type_measure_minkowski_constructions L => p.1.P)
    (fun p hp => ((mem_frobenius_twist_primes_finset_iff σ S p).1 hp).1)]
  beta_reduce
  refine Finset.sum_congr rfl fun P h_weighted_homog_sum => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : good_function_structure_probabilistic_independence_bounds L P
  · rw [prime_splitting_count_via_predicate (frobenius_twist_primes_finset σ S) P hP (fun ι => ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι => by rw [mem_frobenius_twist_primes_finset_iff]; exact and_iff_right h_weighted_homog_sum)]
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hF : arith_frob_density L σ (P : ℕ) =
        (Nat.card {ι : 𝓞 L →+* algebraic_closure_zmod P // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ)} : ℝ) /
          Module.finrank ℚ L :=
      additive_combinatorics_sieve.fixed_count_formula_unramified (L := L) hP σ
    rw [hF]
    field_simp
  · have h0 : arith_frob_density L σ (P : ℕ) = 0 := by
      unfold arith_frob_density
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hP h
    rw [no_primes_above_conductor_filter (frobenius_twist_primes_finset σ S) P hP, h0]
    simp

open Classical in
theorem sum_log_primes_splitting (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ primes_in_set_finset (L := L) S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S.filter (fun P => good_function_structure_probabilistic_independence_bounds L P), Real.log (P : ℕ) * f P := by
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := primes_in_set_finset (L := L) S) (t := S) (g := fun p : place_type_measure_minkowski_constructions L => p.1.P)
    (fun p hp => (mem_primes_in_set_finset_iff S p).1 hp), Finset.sum_filter]
  beta_reduce
  refine Finset.sum_congr rfl fun P h_weighted_homog_sum => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : good_function_structure_probabilistic_independence_bounds L P
  · rw [prime_splitting_count_via_predicate (primes_in_set_finset S) P hP (fun _ => True)
      (fun ι => by rw [mem_primes_in_set_finset_iff]; exact iff_true_intro h_weighted_homog_sum),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), card_ring_hom_onto_residue_field P hP, if_pos hP]
    field_simp
  · rw [no_primes_above_conductor_filter (primes_in_set_finset S) P hP, if_neg hP]
    simp

end additive_combinatorics_sieve.Field.field_galois_approximation
