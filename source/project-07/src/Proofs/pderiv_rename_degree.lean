module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial
open Fintype (card)

namespace field_lift_preservation

section approximation_condition_weighted_triple_approximation

variable {σ τ : Type}

theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem rename_height {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem approximation_monotone_in_degree_approximation_ring_operations {K : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hg hb, hx⟩

theorem evaluation_degree_invariant_under_equiv {K : Type} [CommRing K] {g : ℕ} {y : τ → K} {x : K} (e : σ ≃ τ)
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  refine ⟨rename (Option.map e.symm) H, ?_, rename_height (Option.map_injective e.symm.injective) hb, ?_⟩
  · exact (rename_injective _ (Option.map_injective e.symm.injective)).ne_iff' (map_zero _) |>.mpr hH
  · have hcomp : (fun o : Option σ => o.elim x (y ∘ e)) ∘ Option.map e.symm = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hcomp]
    exact hx

theorem interpolated_element_is_algebraic {K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (h : bounded_dependence_with_constant g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  obtain ⟨H, hH, -, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := h
  have hind := (hy.option_iff_transcendental x).mpr hx
  apply hH
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  apply hind
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact house_zero_eq_zero_house_function_and_theta_polynomials

end approximation_condition_weighted_triple_approximation

section iterated_pderiv_height

variable {σ τ R : Type} [CommRing R]

theorem pderiv_commutes_with_rename_degree_rename_pderiv_tools {f : σ → τ} (hf : Function.Injective f) (k : σ) (p : MvPolynomial σ R) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply, hf.eq_iff]
    split_ifs <;> simp

theorem pderiv_zero_for_unmapped_variable {f : σ → τ} {l : τ} (hl : ∀ k, f k ≠ l) (p : MvPolynomial σ R) :
    pderiv l (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, (hl i).symm]

theorem pderiv_rename_injective_approximation_algebraic_properties {F : Type} [Field F] [Fintype σ] [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (u z : τ → F) (P : MvPolynomial σ ℤ) :
    ∑ l, u l * aeval z (pderiv l (rename f P)) = ∑ k, u (f k) * aeval (z ∘ f) (pderiv k P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun l _ hl => ?_,
    Finset.sum_image fun a _ b _ hab => hf hab]
  · simp [pderiv_commutes_with_rename_degree_rename_pderiv_tools hf, aeval_rename]
  · rw [pderiv_zero_for_unmapped_variable fun k hk => hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩), map_zero, mul_zero]

variable {γ F : Type} [Field F]

theorem iterated_aeval_compose (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) = aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, aeval_X, hp, Sum.elim_inl, Sum.elim_inr, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem pderiv_of_aeval_sum_elim (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl j => simp [Derivation.leibniz, hp]
    | inr s =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply,
        Sum.inr.injEq, map_add]
      split_ifs <;> simp

end iterated_pderiv_height

section joint_entropy_with_auxiliary

variable {σ : Type} (S : galois_descent_data_galois_descent_heights σ) (ν : Type)

def sum_inl_inr_embedding : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

theorem sum_inl_inr_embedding_is_injective : Function.Injective (sum_inl_inr_embedding S ν) := by
  rintro (a | a) (b | b) h <;> simp_all [sum_inl_inr_embedding]

theorem sum_elim_compose_embedding {K : Type} (c : S.γ → K) (x : σ ⊕ ν → K) :
    Sum.elim c x ∘ sum_inl_inr_embedding S ν = Sum.elim c (x ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

def disj_sum_finset : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

variable {ν}

def extend_polynomial_map (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ
  | .inl j => rename Sum.inl (S.H j)
  | .inr (.inl s) => rename (sum_inl_inr_embedding S ν) (S.R s)
  | .inr (.inr n) => rename Sum.inr (ρ n)

variable {S}

theorem extend_polynomial_map_preserves_degree {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, main_estimates_and_descent g (ρ i)) (hS : S.size_bound_class g) :
    ∀ i, main_estimates_and_descent g (extend_polynomial_map S ρ i)
  | .inl j => rename_height Sum.inl_injective (hS.2.1 j)
  | .inr (.inl s) => rename_height (sum_inl_inr_embedding_is_injective S ν) (hS.2.2 s)
  | .inr (.inr n) => rename_height Sum.inr_injective (hρ n)

theorem extend_solution_preserves_relation [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F : Type} [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {c : S.γ → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hx : trivial_square_zero_spec ρ x v) (hS : S.extended_graph_type c (x ∘ Sum.inl)) :
    jacobian_nondegeneracy_algebraic_independence_bounding (disj_sum_finset S ν) (extend_polynomial_map S ρ) (Sum.elim c x) := by
  refine ⟨?_, fun u hu h_linear_map_3 => ?_⟩
  · rintro (j | s | n) hi
    · simpa [extend_polynomial_map, aeval_rename] using hS.1.1 j (by simpa [disj_sum_finset] using hi)
    · rw [extend_polynomial_map, aeval_rename, sum_elim_compose_embedding, ← iterated_aeval_compose]
      exact hS.2.1 s (by simpa [disj_sum_finset] using hi)
    · simpa [extend_polynomial_map, aeval_rename] using hx.1 n
  have h1 : ∀ j, u (.inl j) = 0 := by
    have := hS.1.2 (u ∘ Sum.inl) (fun j hj => hu _ (by simp [disj_sum_finset, hj])) fun j hj => by
      have h := h_linear_map_3 (.inl j) (by simp [disj_sum_finset, hj])
      rw [extend_polynomial_map, pderiv_rename_injective_approximation_algebraic_properties Sum.inl_injective] at h
      simpa using h
    exact fun j => congrFun this j
  have h2 : ∀ s, u (.inr (.inl s)) = 0 := by
    have := hS.2.2 (fun s => u (.inr (.inl s))) (fun s hs => hu _ (by simp [disj_sum_finset, hs])) fun s hs => by
      have h := h_linear_map_3 (.inr (.inl s)) (by simp [disj_sum_finset, hs])
      rw [extend_polynomial_map, pderiv_rename_injective_approximation_algebraic_properties (sum_inl_inr_embedding_is_injective S ν), sum_elim_compose_embedding, Fintype.sum_sum_type] at h
      simpa [sum_inl_inr_embedding, h1, pderiv_of_aeval_sum_elim, iterated_aeval_compose] using h
    exact fun s => congrFun this s
  have h3 : ∀ n, u (.inr (.inr n)) = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (v := fun n => u (.inr (.inr n))) (funext fun n => by
      have h := h_linear_map_3 (.inr (.inr n)) (by simp [disj_sum_finset])
      rw [extend_polynomial_map, pderiv_rename_injective_approximation_algebraic_properties Sum.inr_injective, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec, dotProduct, h2, mul_comm] using h)
    exact fun n => congrFun this n
  funext i
  rcases i with j | s | n
  exacts [h1 j, h2 s, h3 n]

end joint_entropy_with_auxiliary

section Bounds

variable {G G' : ℕ → ℕ}

theorem growth_lower_bound_degree_rename_pderiv_tools (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 5 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 5 * b ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun b => (by omega : b ≤ 5 * b).trans (growth_lower_bound_degree_rename_pderiv_tools hG b)) k _

theorem lift_growth_lower_bound_degree_rename_pderiv_tools (h : Lift G G') (g : ℕ) : 5 * g ≤ G' g :=
  (growth_lower_bound_degree_rename_pderiv_tools h.1 g).trans ((iterate_monotone_teichmuller_lift_construction_3 h.1 (by norm_num : 1 ≤ 99) g).trans (h.2 g))

theorem lift_doubling_bound (h : Lift G G') (g : ℕ) : G (2 * g) ≤ G' g := by
  have h2 : G (2 * g) ≤ G^[2] g :=
    h.1.1 ((by omega : 2 * g ≤ 5 * g).trans (growth_lower_bound_degree_rename_pderiv_tools h.1 g))
  exact h2.trans ((iterate_monotone_teichmuller_lift_construction_3 h.1 (by norm_num : 2 ≤ 99) g).trans (h.2 g))

end Bounds

section good_hypothesis

variable {σ : Type} (S : galois_descent_data_galois_descent_heights σ) (ν : Type)

def index_equiv_sum : S.U ⊕ S.T ≃ disj_sum_finset S ν :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨.inl j.1, by simp [disj_sum_finset]⟩) fun s => ⟨.inr (.inl s.1), by simp [disj_sum_finset]⟩)
    ⟨by rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> simp_all [Subtype.ext_iff], by
      rintro ⟨j | s | n, h⟩
      · exact ⟨.inl ⟨j, by simpa [disj_sum_finset] using h⟩, rfl⟩
      · exact ⟨.inr ⟨s, by simpa [disj_sum_finset] using h⟩, rfl⟩
      · simp [disj_sum_finset] at h⟩

theorem index_equiv_composition {K : Type} (w : S.γ ⊕ (σ ⊕ ν) → K) :
    (fun t : disj_sum_finset S ν => w t) ∘ index_equiv_sum S ν = S.combined_evaluation_algebraic_independence_bounding (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

end good_hypothesis

section Basis

variable {K α β γ ι : Type} [Field K] [CharZero K]

theorem transcendence_basis_split [Finite ι] (a : α → K) (b : β → K) (c : γ → K) (w : ι → K)
    (hind : AlgebraicIndependent ℚ (Sum.elim a b)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j)) (hw : gen w = ⊤)
    (hK : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))) (w l)) :
    IsTranscendenceBasis (gen c) b := by
  set infinite_place_coefficient_data := IntermediateField.adjoin ℚ (Set.range a)
  have hswap : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by
    funext z
    cases z <;> rfl
  have hb₀ : AlgebraicIndependent infinite_place_coefficient_data b := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hswap ▸ hind.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap))).2
  have hle : infinite_place_coefficient_data ≤ gen c := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  let _ : Algebra infinite_place_coefficient_data (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower infinite_place_coefficient_data (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic infinite_place_coefficient_data (gen c) := ⟨fun z => by
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : gen c ≤ (algebraicClosure infinite_place_coefficient_data K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact mem_algebraicClosure_iff.mpr (hc j))
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom infinite_place_coefficient_data (gen c) K) Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z.2))⟩
  have hb : AlgebraicIndependent (gen c) b := hb₀.extendScalars (gen c)
  refine hb.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp ?_)
  set L := IntermediateField.adjoin (gen c) (Set.range b)
  set κ₁ := IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))
  have hle₁ : κ₁ ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i | i, rfl⟩
    · show a i ∈ L
      exact L.algebraMap_mem ⟨a i, ha i⟩
    · show b i ∈ L
      exact IntermediateField.subset_adjoin (gen c) (Set.range b) (Set.mem_range_self i))
  let φ : κ₁ →+* L :=
    { toFun := fun z => ⟨z, hle₁ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra κ₁ L := φ.toAlgebra
  have : IsScalarTower κ₁ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : gen w ≤ (algebraicClosure κ₁ K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact mem_algebraicClosure_iff.mpr (hK l))
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic κ₁ z := mem_algebraicClosure_iff.mp (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (by rw [hw]; trivial))
  have hinj : Function.Injective (algebraMap κ₁ L) := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  exact hz.extendScalars hinj

end Basis

end field_lift_preservation

open field_lift_preservation in
theorem field_module_instance_field_extension_transfer_3 : field_lift_preservation := by
  intro dual lift etale G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ h_intro_55 htan hat
  classical
  have jacobian_nondegenerate : size_bound_class.coordinate_complexity_bound G := hL.2.2.2.2.2.2.2.2.2.1
  have h_map_eq := extend_solution_preserves_relation htan hat
  obtain ⟨K, _, _, w, hgen, hspec, house_zero_eq_zero_house_function_and_theta_polynomials, hind⟩ :=
    lift (S.γ ⊕ (σ ⊕ ν)) F (disj_sum_finset S ν) (extend_polynomial_map S ρ) (Sum.elim c x) h_map_eq
  have h_main_result : jacobian_nondegeneracy_algebraic_independence_bounding (disj_sum_finset S ν) (extend_polynomial_map S ρ) w :=
    etale _ K F (disj_sum_finset S ν) (extend_polynomial_map S ρ) w (Sum.elim c x) hspec house_zero_eq_zero_house_function_and_theta_polynomials h_map_eq
  have h_generic : AlgebraicIndependent ℚ (S.combined_evaluation_algebraic_independence_bounding (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) := by
    rw [← index_equiv_composition]
    exact hind.comp _ (index_equiv_sum S ν).injective
  have n_d1_card_le_g2 : card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
    rw [Fintype.card_sum]
    have := h_intro_55.1
    omega
  have hsize : ∀ l, bounded_dependence_with_constant (G' g) (S.combined_evaluation_algebraic_independence_bounding (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) (w l) := fun l => by
    have h := jacobian_nondegenerate (2 * g) _ K (disj_sum_finset S ν) (extend_polynomial_map S ρ) w n_d1_card_le_g2
      (fun i _ => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (extend_polynomial_map_preserves_degree hρ h_intro_55 i)) h_main_result l
    have h' := evaluation_degree_invariant_under_equiv (index_equiv_sum S ν) h
    rw [index_equiv_composition] at h'
    exact approximation_monotone_in_degree_approximation_ring_operations (lift_doubling_bound hGG' g) h'
  have struct_equiv_sub : val_in_adjoin (w ∘ Sum.inl) c := fun f hf => by
    have := hspec (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have aeval_outside_s_zero : ∀ j ∉ S.U, aeval (w ∘ Sum.inl) (S.H j) = 0 := fun j hj => by
    have := house_zero_eq_zero_house_function_and_theta_polynomials (.inl j) (by simpa [disj_sum_finset] using hj)
    rwa [extend_polynomial_map, aeval_rename] at this
  have h_jacobian_bound_2 : jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H (w ∘ Sum.inl) := etale S.γ K F S.U S.H (w ∘ Sum.inl) c struct_equiv_sub aeval_outside_s_zero hat.1
  let eT : Fin (card S.T) ≃ S.T := (Fintype.equivFin S.T).symm
  let a : S.U → K := fun j => w (.inl j)
  let b : Fin (card S.T) → K := fun i => w (.inr (.inl (eT i)))
  have hab : Sum.elim a b = S.combined_evaluation_algebraic_independence_bounding (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) ∘ Equiv.sumCongr (Equiv.refl _) eT := by
    funext z
    cases z <;> rfl
  have alg_indep_pair : AlgebraicIndependent ℚ (Sum.elim a b) := by
    rw [hab]
    exact h_generic.comp _ (Equiv.injective _)
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl)) b := by
    refine transcendence_basis_split a b (w ∘ Sum.inl) w alg_indep_pair
      (fun j => IntermediateField.subset_adjoin ℚ _ ⟨j.1, rfl⟩) (fun j => ?_) hgen fun l => ?_
    · exact interpolated_element_is_algebraic (alg_indep_pair.comp Sum.inl Sum.inl_injective)
        (jacobian_nondegenerate g S.γ K S.U S.H (w ∘ Sum.inl) h_intro_55.1 (fun i _ => h_intro_55.2.1 i) h_jacobian_bound_2 j)
    · rw [hab] at alg_indep_pair ⊢
      exact interpolated_element_is_algebraic alg_indep_pair (evaluation_degree_invariant_under_equiv _ (hsize l))
  obtain ⟨D, h_dual_result_2, h_matrix_identity_2⟩ := dual K (gen (w ∘ Sum.inl)) _ b hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    have htop : IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (by rw [hgen]; trivial)
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range w)
  let X : transcendence_data_diophantine_approximation_framework_2 :=
    { K := K, κ := gen (w ∘ Sum.inl), fg_condition := IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
      fg := hfg, s := card S.T, T := b, basis := hbasis, D := D, vertical := h_dual_result_2, dual := h_matrix_identity_2 }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, eT, fun i => rfl, ⟨h_generic, rfl, ?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hgen
  · have hU : card S.U ≤ card S.γ := by
      rw [Fintype.card_coe]
      exact S.U.card_le_univ
    have hT : card S.T ≤ card σ := by
      rw [Fintype.card_coe]
      exact S.T.card_le_univ
    have h5 := lift_growth_lower_bound_degree_rename_pderiv_tools hGG' g
    have := h_intro_55.1
    simp only [Fintype.card_sum] at hcard ⊢
    show card S.U + card S.T + card S.γ + (card σ + card ν) + card S.T ≤ G' g
    omega
  · exact ⟨fun j => hsize _, fun l => hsize _, fun i => hsize _⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hspec
  · have := house_zero_eq_zero_house_function_and_theta_polynomials (.inr (.inr i)) (by simp [disj_sum_finset])
    rwa [extend_polynomial_map, aeval_rename] at this

end bounded_height_framework.V.algebraic_independence_bounding.Field
