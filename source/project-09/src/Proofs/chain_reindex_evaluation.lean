import Proofs.computable_poly_axioms
import Proofs.computable_fn_closure

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties

namespace implication_to

def reindex_chain (ρ : ℕ → ℕ) (c : signed_nat_list) : signed_nat_list := c.map fun m => (m.1, m.2.map ρ)

def pre (t : ℕ) (c : signed_nat_list) : signed_nat_list := c.map fun m => (m.1, t :: m.2)

def multiset_nil : signed_nat_list := [(false, [])]

def truncation_cone_approximation (E : List signed_nat_list) (z : ℕ → ℂ) : Prop := ∀ c ∈ E, c.val z = 0

theorem reindex_chain_eval {R : Type} [CommRing R] (ρ : ℕ → ℕ) (c : signed_nat_list) (z : ℕ → R) :
    (reindex_chain ρ c).val z = c.val (z ∘ ρ) := by
  simp [reindex_chain, signed_nat_list.val, Function.comp_def]

theorem prepend_chain_eval {R : Type} [CommRing R] (t : ℕ) (c : signed_nat_list) (z : ℕ → R) :
    (pre t c).val z = z t * c.val z := by
  induction c with
  | nil => simp [pre, signed_nat_list.val]
  | cons m c ih =>
    simp only [pre, signed_nat_list.val, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem val_append {R : Type} [CommRing R] (p q : signed_nat_list) (z : ℕ → R) :
    (p ++ q).val z = p.val z + q.val z := by
  simp [signed_nat_list.val]

theorem valuation_one_height_bound_algebraic_independence {R : Type} [CommRing R] (z : ℕ → R) : multiset_nil.val z = 1 := by
  simp [multiset_nil, signed_nat_list.val]

theorem poly_val_neg_one {R : Type} [CommRing R] (z : ℕ → R) : signed_nat_list.val z [(true, [])] = -1 := by
  simp [signed_nat_list.val]

theorem poly_val_map_commute {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : signed_nat_list) (z : ℕ → R) :
    f (c.val z) = c.val (f ∘ z) := by
  simp [signed_nat_list.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem aeval_X_eq_val (c : signed_nat_list) (x : ℕ → ℂ) : aeval x (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val x := by
  have h := poly_val_map_commute (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) x).toRingHom c X
  simpa [Function.comp_def] using h

theorem interleave_even_index_computable_relations_and_chain_vanishing (x y : ℕ → ℂ) (k : ℕ) : matrix_patch x y (2 * k) = x k := by
  unfold matrix_patch; split_ifs with h
  · congr 1; omega
  · omega

theorem interleave_odd_index_computable_relations_and_chain_vanishing (x y : ℕ → ℂ) (k : ℕ) : matrix_patch x y (2 * k + 1) = y k := by
  unfold matrix_patch; split_ifs with h
  · omega
  · congr 1; omega

theorem interleave_deinterleave_inv (u : ℕ → ℂ) : matrix_patch (fun i => u (2 * i)) (fun i => u (2 * i + 1)) = u := by
  funext j; unfold matrix_patch; split_ifs with h <;> dsimp only <;> congr 1 <;> omega

theorem interleave_ring_hom_commute (σ : ℂ →+* ℂ) (x y : ℕ → ℂ) : matrix_patch (σ ∘ x) (σ ∘ y) = σ ∘ matrix_patch x y := by
  funext j; unfold matrix_patch; simp only [Function.comp]; split_ifs <;> rfl

theorem vanishes_empty_list (z : ℕ → ℂ) : truncation_cone_approximation [] z := by simp [truncation_cone_approximation]

theorem vanishes_singleton (c : signed_nat_list) (z : ℕ → ℂ) : truncation_cone_approximation [c] z ↔ c.val z = 0 := by simp [truncation_cone_approximation]

theorem vanishes_cons (c : signed_nat_list) (E : List signed_nat_list) (z : ℕ → ℂ) : truncation_cone_approximation (c :: E) z ↔ c.val z = 0 ∧ truncation_cone_approximation E z := by
  simp [truncation_cone_approximation]

theorem vanishes_map_reindex (ρ : ℕ → ℕ) (E : List signed_nat_list) (z : ℕ → ℂ) : truncation_cone_approximation (E.map (reindex_chain ρ)) z ↔ truncation_cone_approximation E (z ∘ ρ) := by
  simp only [truncation_cone_approximation, List.forall_mem_map, reindex_chain_eval]

theorem vanishes_flatMap {β : Type} (l : List β) (g : β → List signed_nat_list) (z : ℕ → ℂ) :
    truncation_cone_approximation (l.flatMap g) z ↔ ∀ b ∈ l, truncation_cone_approximation (g b) z :=
  ⟨fun h b hb c hc => h c (List.mem_flatMap.2 ⟨b, hb, hc⟩), fun h c hc => by
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc; exact h b hb c hc⟩

section Computability

variable {α : Type} [Primcodable α]

theorem computable_reindex_single {ρ : α × ℕ → ℕ} {c : α → signed_nat_list} (hρ : Computable ρ) (hc : Computable c) :
    Computable fun a => reindex_chain (fun j => ρ (a, j)) (c a) :=
  number_field_discriminant_height_bounds.computable_function_closure_3.map hc (h := fun a m => (m.1, m.2.map fun j => ρ (a, j)))
    ((Computable.fst.comp Computable.snd).pair (number_field_discriminant_height_bounds.computable_function_closure_3.map (Computable.snd.comp Computable.snd)
      (h := fun x j => ρ (x.1, j)) (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

theorem computable_map_reindex_list {ρ : α × ℕ → ℕ} {E : α → List signed_nat_list} (hρ : Computable ρ) (hE : Computable E) :
    Computable fun a => (E a).map (reindex_chain fun j => ρ (a, j)) :=
  number_field_discriminant_height_bounds.computable_function_closure_3.map hE (h := fun a c => reindex_chain (fun j => ρ (a, j)) c)
    (computable_reindex_single (ρ := fun p : (α × signed_nat_list) × ℕ => ρ (p.1.1, p.2))
      (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) Computable.snd)

theorem computable_pre {t : ℕ} {c : α → signed_nat_list} (hc : Computable c) : Computable fun a => pre t (c a) :=
  number_field_discriminant_height_bounds.computable_function_closure_3.map hc (h := fun _ m => (m.1, t :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (Computable.snd.comp Computable.snd) (Computable.const t)))

end Computability

end implication_to

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
