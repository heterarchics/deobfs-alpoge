import Proofs.valuation_bounded_independent

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

def pairwise_independent : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), valuation_trivial_on_base_valuation_implication_chain_2 F v →
  (∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) → LinearIndependent F f) ∧
    ∀ z, z ≠ 0 → IsAlgebraic F z → v z = 1

def gauss_valuation_existence : Prop := ∀ (M σ : Type) [Field M] (v : Valuation M ℝ≥0) (q : σ → ℝ≥0), (∀ i, q i ≠ 0) →
  ∃ w : Valuation (MvPolynomial σ M) ℝ≥0, ∀ P, w P = P.support.sup fun α => v (P.coeff α) * α.prod fun i n => q i ^ n

def valuation_interpolation_property : Prop := ∀ (F M σ : Type) [Field F] [Field M] [Algebra F M] (x : σ → M) (q : σ → ℝ≥0),
  AlgebraicIndependent F x → (∀ i, q i ≠ 0) → ∃ v, valuation_trivial_on_base_valuation_implication_chain_2 F v ∧ ∀ i, v (x i) = q i

def exact_normal_structure : Prop := ∀ (M : Type) [Field M] (A B : Finset M), ∃ S, A ⊆ S ∧ B ⊆ S ∧ norm_of_finset id S = norm_of_finset id A + norm_of_finset id B

def val_subring_condition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (A B : Finset M), adjoin_is_algebraic_valuation_implication_chain_2 F A →
  ∃ c : ℕ, c • norm_of_finset id A - norm_of_finset id B ∈ algebraic_independence_bounding F

def rank_function_characterization : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (η : Finset M → ℝ), is_height_function F η →
  (∀ A B S, norm_of_finset id S = norm_of_finset id A + norm_of_finset id B → η S = η A + η B) ∧ ∀ A B, norm_of_finset id B - norm_of_finset id A ∈ algebraic_independence_bounding F → η A ≤ η B

def local_division_axiom : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E),
  AlgebraicIndependent M w → ∀ φ (r : ℕ) (f : Fin r → M) (c : Fin r → MvPolynomial (Option ι) F),
    (∀ l, f l ∈ bounded_set_by_valuation_function F φ) → ∑ l, MvPolynomial.aeval
      (fun o : Option ι => o.elim (∑ i ∈ s, w i * algebraMap M E (a i)) w) (c l) * algebraMap M E (f l) = 0 →
      ∃ Q : MvPolynomial (Option ι) M, (∀ α, Q.coeff α ∈ bounded_set_by_valuation_function F (φ - norm_of_finset a s)) ∧
        ∑ l, MvPolynomial.map (algebraMap F M) (c l) * .C (f l) = (.X none - ∑ i ∈ s, .X (some i) * .C (a i)) * Q

def matrix_reduction_step : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E) (y : E),
  y = ∑ i ∈ s, w i * algebraMap M E (a i) → AlgebraicIndependent M w →
  AlgebraicIndependent F (fun o : Option ι => o.elim y w) → ∀ φ d e, bounded_independent_size F (bounded_set_by_valuation_function F (φ - norm_of_finset a s)) d →
    bounded_independent_size (adjoin F (insert y (range w))) (algebraMap M E '' bounded_set_by_valuation_function F φ) e → bounded_independent_size F (bounded_set_by_valuation_function F φ) (d + e)

def valuation_bound_m (m : ℕ) : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι)
  (W : Fin m × ι → E), AlgebraicIndependent M W → alg_indep_finite_dim F (scaled_y0 W a fun _ => s) → ∀ n : ℕ,
    bounded_independent_size F (bounded_set_by_valuation_function F (n • norm_of_finset a s)) (degree_2 F (scaled_y0 W a fun _ => s) * (n + m).choose m)

def valuation_bound_m_plus_one (m : ℕ) : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s₀ s : Finset ι)
  (W : Fin (m + 1) × ι → E), AlgebraicIndependent M W → alg_indep_finite_dim F (scaled_y0 W a (Fin.cons s₀ fun _ => s)) →
    ∀ (n : ℕ) φ d, φ ≤ n • norm_of_finset a s → bounded_independent_size F (bounded_set_by_valuation_function F (φ - norm_of_finset a s₀)) d →
      bounded_independent_size F (bounded_set_by_valuation_function F φ) (d + degree_2 F (scaled_y0 W a (Fin.cons s₀ fun _ => s)) * (n + m).choose m)

def valuation_bound_induction_step_valuation_implication_chain_2 : Prop := ∀ m, valuation_bound_m m → valuation_bound_m_plus_one m

def valuation_bound_induction_setup : Prop := valuation_bound_m 0 ∧ ∀ m, valuation_bound_m_plus_one m → valuation_bound_m (m + 1)

def Lift : Prop := ∀ (M σ : Type) [Field M], (∃ (E : Type) (_ : Field E) (_ : Algebra M E) (W : σ → E), good_element_structure_derivation_valuation_approximation M W) ∧
  ∀ (E : Type) [Field E] [Algebra M E] (W W' : σ → E), good_element_structure_derivation_valuation_approximation M W → good_element_structure_derivation_valuation_approximation M W' → ∃ τ : E ≃ₐ[M] E, ∀ p, τ (W p) = W' p

def valuation_filter_properties : Prop := ∀ (F M σ τ : Type) [Field F] [Field M] [Algebra F M] [Fintype σ] [Fintype τ] (z : σ → M)
  (y : τ → M), AlgebraicIndependent F z → (∀ i, IsAlgebraic (adjoin F (range y)) (z i)) →
    Fintype.card σ ≤ Fintype.card τ

def matroid_extension : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M],
  ((⊤ : IntermediateField F M).FG → ∃ (m : ℕ) (x : Fin m → M), alg_indep_finite_dim F x) ∧
    ∀ (m : ℕ) (x y : Fin m → M), alg_indep_finite_dim F x → AlgebraicIndependent F y → alg_indep_finite_dim F y

def approximate_valuation_extension : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (σ τ : Type) (x : σ → M) (W : τ → E), alg_indep_finite_dim F x → good_element_structure_derivation_valuation_approximation M W →
  alg_indep_finite_dim (adjoin F (range W)) fun i => algebraMap M E (x i)

def ext_compatibility_structure : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (j : Fin m), good_element_structure_derivation_valuation_approximation M W → IsAlgebraic (adjoin F (scaled_y0 W a A '' {.inr j}ᶜ)) (scaled_y0 W a A (.inr j)) →
    ∀ i ∈ A j, IsAlgebraic (adjoin F (scaled_y0 W a A '' {.inr j}ᶜ)) (algebraMap M E (a i))

def independent_pair_structure : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), alg_indep_finite_dim F x → good_element_structure_derivation_valuation_approximation M W → (∀ j, adjoin_is_algebraic_valuation_implication_chain_2 F (A j)) →
    AlgebraicIndependent (adjoin F (range W)) fun j => scaled_y0 W id A (.inr j)

def Indep : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), alg_indep_finite_dim F x → good_element_structure_derivation_valuation_approximation M W → (∀ j, adjoin_is_algebraic_valuation_implication_chain_2 F (A j)) → alg_indep_finite_dim F (scaled_y0 W id A)

def perm_invariant_degree : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)), good_element_structure_derivation_valuation_approximation M W → degree_2 F (scaled_y0 W a (A ∘ σ)) = degree_2 F (scaled_y0 W a A)

def theta_map_rational_linear : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (N : IntermediateField F E),
  (∀ S : Set E, S ⊆ N → adjoin M S = ⊤ → FiniteDimensional N E → compatibility_condition_extension_data_boundedness N (range (algebraMap M E)) (finrank N E)) ∧
    ∀ (S : Set M) (d : ℕ), compatibility_condition_extension_data_boundedness N (Submodule.span N (algebraMap M E '' S) : Set E) d → compatibility_condition_extension_data_boundedness F S d

def bounded_multiset_injection : Prop := ∀ m n : ℕ, ∃ α : Fin ((n + m).choose m) → Fin m →₀ ℕ, Function.Injective α ∧ ∀ i, ∑ j, α i j ≤ n

def main_arithmetic_geometry_results : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (W : Fin m × M → E) (A : Finset M), good_element_structure_derivation_valuation_approximation M W →
  adjoin_is_algebraic_valuation_implication_chain_2 F A → alg_indep_finite_dim F (scaled_y0 W id fun _ => A) → ∃ c : ℕ, ∀ n : ℕ,
    compatibility_condition_extension_data_boundedness F (bounded_set_by_valuation_function F ((n + c) • norm_of_finset id A)) (degree_2 F (scaled_y0 W id fun _ => A) * (n + m).choose m)

def not_algebraically_independent_wrt_bound : Prop := ∀ (F E ι : Type) [Field F] [Field E] [Algebra F E] (a w : ι → E) (s : Finset ι)
  (v : Valuation E ℝ≥0), AlgebraicIndependent F w → (∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) →
    valuation_trivial_on_base_valuation_implication_chain_2 (adjoin F (range w)) v → 1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s

def transcendental_algebraic_transfer : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (S : Set E) (z : Fin r → E),
  alg_indep_finite_dim F x → AlgebraicIndependent (adjoin F S) z → (∀ j, z j ∈ adjoin M S) → ∀ u u' : M,
    Transcendental (adjoin F (S ∪ range z)) (algebraMap M E u) →
      IsAlgebraic (adjoin F (S ∪ range z))⟮algebraMap M E u⟯ (algebraMap M E u')

def valuation_resultant_size : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (W : Fin (r + 1) × M → E)
  (A : Fin (r + 1) → Finset M) (v : Valuation E ℝ≥0), alg_indep_finite_dim F x → AlgebraicIndependent F (scaled_y0 W id A) →
    valuation_trivial_on_base_valuation_implication_chain_2 (adjoin F (scaled_y0 W id A '' {.inr 0}ᶜ)) v →
      1 ⊔ v (scaled_y0 W id A (.inr 0)) = size (fun a => v (algebraMap M E a)) (A 0)

def transcendental_relfinrank_log_formula : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ (N : finite_intermediate_fields L t),
  ∀ y ∈ N.1, Transcendental L y → finrank L⟮t⟯ N.1 * step_mean (fun b : ring_hom_data L t => Real.log (1 ⊔ b.1 y : ℝ≥0)) =
    L⟮y⟯.relfinrank (N.1.restrictScalars L)

def alg_closed_relfinrank_galois_index : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosed Ω]
  (A B : IntermediateField F Ω), A ≤ B → Algebra.IsAlgebraic A Ω →
    A.relfinrank B = B.fixingSubgroup.relIndex A.fixingSubgroup

def group_relindex_homomorphism_formula : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (ρ : G →* Γ) (H S : Subgroup G), H ≤ S → S.map ρ = ⊤ →
  H.relIndex S = (H.map ρ).index * (H ⊓ ρ.ker).relIndex (S ⊓ ρ.ker)

def surjective_pair_condition : Prop := holds_for_all_towers fun F L Ω _ _ _ _ _ _ _ => IsAlgClosed Ω → ∀ y : Ω, Transcendental L y →
  Algebra.IsAlgebraic L⟮y⟯ Ω → ∀ σ : L ≃ₐ[F] L, ∃ τ : Ω ≃ₐ[F] Ω, τ y = y ∧
    ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l)

def index_type_resolution_approximation_system : Prop := holds_for_all_towers fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∃ c : ℕ, ∀ y : E, Transcendental F y → Algebra.IsAlgebraic F⟮y⟯ E → finrank F⟮y⟯ E =
    c * (algebraicClosure F Ω)⟮algebraMap E Ω y⟯.relfinrank (adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)))

def transcendental_degree_log_proportionality : Prop := holds_for_all_towers fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∀ t : E, Transcendental F t → FiniteDimensional F⟮t⟯ E → transcendental_extension_setup (algebraicClosure F Ω) (algebraMap E Ω t) ∧
    ∀ y : E, Transcendental F y → FiniteDimensional F⟮y⟯ E → (finrank F⟮y⟯ E : ℝ) = finrank F⟮t⟯ E *
      step_mean fun b : ring_hom_data (algebraicClosure F Ω) (algebraMap E Ω t) => Real.log (1 ⊔ b.1 (algebraMap E Ω y) : ℝ≥0)

def admissibility_conditions_scheme_height_bounds : Prop := holds_for_all_towers fun F M E _ _ _ _ _ _ _ => CharZero F → ∀ (r : ℕ) (x : Fin (r + 1) → M)
  (W : Fin (r + 1) × M → E) (A : Fin r → Finset M), alg_indep_finite_dim F x → good_element_structure_derivation_valuation_approximation M W → (∀ j, adjoin_is_algebraic_valuation_implication_chain_2 F (A j)) →
    ∃ (η : Finset M → ℝ) (γ : ℝ), is_height_function F η ∧ 0 < γ ∧ ∀ B, adjoin_is_algebraic_valuation_implication_chain_2 F B → (degree_2 F (scaled_y0 W id (Fin.cons B A)) : ℝ) = γ * η B

def entropy_structure : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (r : ℕ) (x : Fin (r + 1) → M),
  alg_indep_finite_dim F x → ∃ I : (Fin (r + 1) → Finset M) → ℕ, bounded_invariant F I

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
