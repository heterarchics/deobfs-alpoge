module

public import Proofs.tensor_refinement

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
variable {A B : Type}

structure delta_function_structure (e : weighted_family A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace delta_function_structure
variable {e e' : weighted_family A} {f : weighted_family B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l} {ψ : B → ∀ l, f.X l}

theorem step_integral (h : delta_function_structure e φ) (x) : e.step_integral x = e.kronecker_delta_index := by simp [weighted_family.step_integral, h.wt]

theorem trivial_character_support (h : delta_function_structure e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω := by
  by_contra hn
  exact hx (h.zero ω x hn)

theorem mapped_sub (h : delta_function_structure e φ) (h' : delta_function_structure e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (hw : e.kronecker_delta_index ≤ e'.kronecker_delta_index)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) : e.structure_dominance_transitive_closure e' := by
  classical
  let P : Finset grid_pair := univ.image e.d ∪ univ.image e'.d
  let S : local_coupling ℚ e.X e'.X e.d e'.d :=
    { Z := P
      place := Subtype.val
      p l := ⟨e.d l, mem_union_left _ (mem_image_of_mem _ (mem_univ l))⟩
      p' l := ⟨e'.d l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
      hp _ := rfl
      hp' _ := rfl
      A z x x' := if ∃ ω, (∀ l, e.d l = z → x l = φ ω l) ∧ ∀ l, e'.d l = z → x' l = φ' ω l then 1 else 0
      loc z x₁ x₂ x₁' x₂' h₁ h₂ := by
        refine if_congr (exists_congr fun ω => and_congr ?_ ?_) rfl rfl
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₁ l (Subtype.ext hl)]
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₂ l (Subtype.ext hl)] }
  refine Relation.ReflTransGen.single ⟨hd, S, fun ω x => ?_, fun _ _ _ _ _ => by rwa [h.step_integral, h'.step_integral]⟩
  rw [Finset.sum_eq_single (φ' ω) (fun x' _ hx' => by rw [h'.zero ω x' hx', mul_zero]) (by simp), h'.one, mul_one]
  by_cases hx : x = φ ω
  · rw [hx, h.one]
    exact (Finset.prod_eq_one fun z _ => ite_eq_left ⟨ω, fun _ _ => rfl, fun _ _ => rfl⟩).symm
  · rw [h.zero ω x hx]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    refine (Finset.prod_eq_zero (mem_univ (S.p l)) (ite_eq_right ?_)).symm
    rintro ⟨ω', h₁, h₂⟩
    exact hl ((h₁ l rfl).trans (hφ l ω ω' h₂).symm)

theorem reindex_T (h : delta_function_structure e φ) (g : B → A) : delta_function_structure (e.reindex_T g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : delta_function_structure e φ) (h' : delta_function_structure f ψ) :
    delta_function_structure (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) where
  one ω := by
    change e.T ω.1 (φ ω.1) * f.T ω.2 (ψ ω.2) = 1
    rw [h.one, h'.one, mul_one]
  zero ω z hz := by
    change e.T ω.1 (fun l => z (.inl l)) * f.T ω.2 (fun l => z (.inr l)) = 0
    by_contra hn
    refine hz (funext fun l => ?_)
    rcases l with l | l
    · exact congrFun (h.trivial_character_support (left_ne_zero_of_mul hn)) l
    · exact congrFun (h'.trivial_character_support (right_ne_zero_of_mul hn)) l
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, h'.wt l x]

theorem tensor_preserves [Fintype A] (h : delta_function_structure e φ) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → grid_pair) : delta_function_structure (e.tensor_preserves M approximation_step_frobenius_approximation_convergence q) fun ω => Sum.rec (φ ω) fun p => approximation_step_frobenius_approximation_convergence p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_contra hn
    simp only [weighted_family.tensor_preserves, ite_eq_right_iff, Classical.not_imp] at hn
    refine hz (funext fun l => ?_)
    rcases l with l | p
    · exact congrFun (h.trivial_character_support hn.2) l
    · exact hn.1 p
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, rfl]

end delta_function_structure

theorem has_property_one (I : Finset Nat_index_type) (j : ℕ) (x : path_2 Nat_index_type) (E : Finset ℝ) :
    delta_function_structure (extended_state_with_energy_construction I j x E) fun ω => Option.rec ω fun e => ω.approximation_step_frobenius_approximation_convergence (x e) where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | e
    exacts [h.1, h.2 e])
  wt _ _ := rfl

theorem trivial_character_nat_construction {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    delta_function_structure (multi_index_state_construction n j ξ) fun ω => Option.rec ω ω where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | i
    exacts [h.1, h.2 i])
  wt _ _ := rfl

def equiv_valuation_padic_valuation_properties [Fintype A] (e e' : weighted_family A) : Prop := e.refinement_chain_implication e' ∧ e'.refinement_chain_implication e

theorem equiv_valuation_padic_valuation_properties.up [Fintype A] {e e' : weighted_family A} (h : equiv_valuation_padic_valuation_properties e e') (c : ℝ) : equiv_valuation_padic_valuation_properties (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem equiv_valuation_padic_valuation_properties.mul [Fintype A] [Fintype B] {e e' : weighted_family A} {f f' : weighted_family B} (h : equiv_valuation_padic_valuation_properties e e') (h' : equiv_valuation_padic_valuation_properties f f') :
    equiv_valuation_padic_valuation_properties (e.mul f) (e'.mul f') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem equivalent_characters_matrix_invariance [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ} (hG : 0 < G)
    {b b' : κ → weighted_family A} {a a' : ι → weighted_family A} (hb : ∀ k, equiv_valuation_padic_valuation_properties (b k) (b' k)) (ha : ∀ i, equiv_valuation_padic_valuation_properties (a i) (a' i))
    (m : Matrix κ ι ℚ) : (onepoint_action s b a m).ex F G = (onepoint_action s b' a' m).ex F G :=
  le_antisymm (matrix_entropy_monotone_indexed_norm_entropy_fiber_2 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (matrix_entropy_monotone_indexed_norm_entropy_fiber_2 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
