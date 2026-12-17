import Proofs.arithmetical_definability

set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.evaluation_construction_data
open MvPolynomial
class has_injective_code (T : Type) where
  cd : T → ℕ
  inj : Function.Injective cd
open has_injective_code
instance : has_injective_code Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
instance : has_injective_code ℕ := ⟨id, fun _ _ h => h⟩
instance : has_injective_code ℤ := ⟨Encodable.encode, Encodable.encode_injective⟩
instance (n : ℕ) : has_injective_code (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance (T : Type) [has_injective_code T] : has_injective_code (Option T) := ⟨fun o => Encodable.encode (o.map cd), Encodable.encode_injective.comp (Option.map_injective inj)⟩
instance (S T : Type) [has_injective_code S] [has_injective_code T] : has_injective_code (S × T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.prodMap inj)⟩
instance (S T : Type) [has_injective_code S] [has_injective_code T] : has_injective_code (S ⊕ T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.sumMap inj)⟩
instance (n : ℕ) (T : Type) [has_injective_code T] : has_injective_code (Fin n → T) := ⟨fun x => Encodable.encode (List.ofFn (cd ∘ x)), fun _ _ h => inj.comp_left (List.ofFn_injective (Encodable.encode_injective h))⟩
def matrix_patch (t u : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then t (n / 2) else u (n / 2)
structure godel_structure where
  G : (ℕ → (ℕ → ℂ) → Prop) → Prop
  add : G fun _ t => t 0 = t 1 + t 2
  mul : G fun _ t => t 0 = t 1 * t 2
  nat : ∀ p, PrimrecPred p → G fun k _ => p k
  not : ∀ P, G P → G fun k t => ¬ P k t
  and : ∀ P Q, G P → G Q → G fun k t => P k t ∧ Q k t
  multi_poly_index_map : ∀ P (g : ℕ → ℕ) (v : ℕ → ℕ → ℕ), G P → Primrec g → Primrec₂ v → G fun k t => P (g k) (t ∘ v k)
  word_map_in_power : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ n < b k, P (k.pair n) t
  all : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P k (matrix_patch t u)
  search : ∀ P, G P → (∀ k t, ∃ N, P (Nat.pair k N) t) → ∃ g : ℕ → ℕ, Computable g ∧ ∀ k t, ∃ N ≤ g k, P (Nat.pair k N) t
def godel_class_exists : Prop := Nonempty godel_structure
def godel_from_consistency : Prop := arithmetical_definability.computable_bounding_function_arithmetical_definability → godel_class_exists
structure low_rank_decomposition_circuit_complexity_encoding_3 where
  L : godel_structure
  α : Type
  enc : α → ℕ
  arr : α → ℕ → ℂ
abbrev top (L : godel_structure) : low_rank_decomposition_circuit_complexity_encoding_3 := ⟨L, ℕ × (ℕ → ℂ), Prod.fst, Prod.snd⟩
section
variable (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)]
abbrev low_rank_decomposition_circuit_complexity_encoding_3.scaled_chain_ratio_function : low_rank_decomposition_circuit_complexity_encoding_3 := ⟨Γ.L, Σ a, ι a, fun z => (Γ.enc z.1).pair (cd z.2), fun z => Γ.arr z.1⟩
abbrev low_rank_decomposition_circuit_complexity_encoding_3.pi_coding : low_rank_decomposition_circuit_complexity_encoding_3 := ⟨Γ.L, Σ a, ι a → ℂ, fun z => Γ.enc z.1, fun z => matrix_patch (Γ.arr z.1) (Function.extend cd z.2 0)⟩
def formula_in_context (P : Γ.α → Prop) : Prop := ∃ P', Γ.L.G P' ∧ ∀ a, P a ↔ P' (Γ.enc a) (Γ.arr a)
def bounded_degree_condition_witness_weighted_valuation (F : Γ.α → ℂ) : Prop := formula_in_context (Γ.pi_coding fun _ => Unit) fun z => z.2 () = F z.1
def adic_completion_fundamentals : Prop := ∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i : ι a, cd i < b (Γ.enc a)) ∧ ∀ n, m (Γ.enc a) n ↔ ∃ i : ι a, cd i = n
variable {ι}
def joint_transcendence_witness (v : ∀ a, ι a) : Prop := ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, cd (v a) = g (Γ.enc a)
abbrev prime_ideal_with_homogeneous_conditions (v : Γ.α → ℕ) : Prop := joint_transcendence_witness Γ v
def valuation_adic_condition (p : Γ.α → Prop) : Prop := ∃ q : ℕ → Prop, PrimrecPred q ∧ ∀ a, p a ↔ q (Γ.enc a)
abbrev complex_family_is_encodable (x : ∀ a, ι a → ℂ) : Prop := bounded_degree_condition_witness_weighted_valuation (Γ.scaled_chain_ratio_function ι) fun z => x z.1 z.2
abbrev compatible_valuation_family_structure (S : ∀ a, Set (ι a → ℂ)) : Prop := formula_in_context (Γ.pi_coding ι) fun z => z.2 ∈ S z.1
def transcendence_period_bounds (P : ∀ a, MvPolynomial (ι a) ℂ) : Prop := (∃ N, prime_ideal_with_homogeneous_conditions Γ N ∧ ∀ a, (P a).totalDegree ≤ N a) ∧ bounded_degree_condition_witness_weighted_valuation (Γ.pi_coding ι) fun z => eval z.2 (P z.1)
def injective_polynomial_tuple (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α) : Prop := Δ.L = Γ.L ∧ prime_ideal_with_homogeneous_conditions Δ (Γ.enc ∘ σ) ∧ ∃ v, Primrec₂ v ∧ ∀ b, Γ.arr (σ b) = Δ.arr b ∘ v (Δ.enc b)
end
def mv_poly_from_option_function {ι : Type} [Fintype ι] {N : ℕ} (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * ∏ j, (w j).elim 1 X
def decode_integer_from_nat {ι : Type} [has_injective_code ι] (A : ℕ) (i : ι) : ℤ := (Denumerable.ofNat (List ℤ) A).getD (cd i) 0
def universally_quantified_property_godel_encoding_and_encodability (Φ : ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)], Prop) : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)], Φ Γ ι
def fintype_indexed_property (Φ : ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] [∀ a, Fintype (ι a)], Prop) : Prop :=
  ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] [∀ a, Fintype (ι a)], adic_completion_fundamentals Γ ι → Φ Γ ι

def morphism_closure_axioms : Prop := universally_quantified_property_godel_encoding_and_encodability fun Γ ι => injective_polynomial_tuple Γ Γ id ∧ injective_polynomial_tuple Γ (Γ.scaled_chain_ratio_function ι) Sigma.fst ∧ injective_polynomial_tuple Γ (Γ.pi_coding ι) Sigma.fst ∧ (joint_transcendence_witness (Γ.scaled_chain_ratio_function ι) fun z => z.2) ∧ (complex_family_is_encodable (Γ.pi_coding ι) fun z => z.2) ∧
  ∀ Δ σ, injective_polynomial_tuple Γ Δ σ → (∀ Θ τ, injective_polynomial_tuple Δ Θ τ → injective_polynomial_tuple Γ Θ (σ ∘ τ)) ∧ (∀ v : ∀ b, ι (σ b), joint_transcendence_witness Δ v → injective_polynomial_tuple (Γ.scaled_chain_ratio_function ι) Δ fun b => ⟨σ b, v b⟩) ∧
    (injective_polynomial_tuple (Γ.pi_coding ι) (Δ.pi_coding fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩) ∧ (∀ P, formula_in_context Γ P → formula_in_context Δ fun b => P (σ b)) ∧ (∀ F, bounded_degree_condition_witness_weighted_valuation Γ F → bounded_degree_condition_witness_weighted_valuation Δ fun b => F (σ b)) ∧ (∀ p, valuation_adic_condition Γ p → valuation_adic_condition Δ fun b => p (σ b)) ∧
    (adic_completion_fundamentals Γ ι → adic_completion_fundamentals Δ fun b => ι (σ b)) ∧ (∀ v : ∀ a, ι a, joint_transcendence_witness Γ v → joint_transcendence_witness Δ fun b => v (σ b)) ∧ ∀ P : ∀ a, MvPolynomial (ι a) ℂ, transcendence_period_bounds Γ P → transcendence_period_bounds Δ fun b => P (σ b)
def encodability_closure_axioms : Prop := (∀ Γ P Q, formula_in_context Γ P → (formula_in_context Γ fun a => ¬ P a) ∧ (formula_in_context Γ Q → formula_in_context Γ fun a => P a ∧ Q a)) ∧ (∀ Γ p, valuation_adic_condition Γ p → formula_in_context Γ p) ∧ fintype_indexed_property fun Γ ι =>
  (∀ P : ∀ a, ι a → Prop, (formula_in_context (Γ.scaled_chain_ratio_function ι) fun z => P z.1 z.2) → formula_in_context Γ fun a => ∀ i, P a i) ∧ ∀ P : ∀ a, (ι a → ℂ) → Prop, (formula_in_context (Γ.pi_coding ι) fun z => P z.1 z.2) →
    (formula_in_context Γ fun a => ∀ x, P a x) ∧ ∀ x, complex_family_is_encodable Γ x → formula_in_context Γ fun a => P a (x a)
def decidability_closure_properties_godel_encoding_and_encodability : Prop := universally_quantified_property_godel_encoding_and_encodability fun Γ ι => ∀ (κ : Γ.α → Type) [∀ a, has_injective_code (κ a)] (n : Γ.α → ℕ), adic_completion_fundamentals Γ (fun _ => Unit) ∧ (prime_ideal_with_homogeneous_conditions Γ n → adic_completion_fundamentals Γ fun a => Fin (n a)) ∧
  (adic_completion_fundamentals Γ ι → (adic_completion_fundamentals Γ fun a => Option (ι a)) ∧ (prime_ideal_with_homogeneous_conditions Γ n → adic_completion_fundamentals Γ fun a => Fin (n a) → ι a) ∧ (adic_completion_fundamentals Γ κ → (adic_completion_fundamentals Γ fun a => ι a × κ a) ∧ adic_completion_fundamentals Γ fun a => ι a ⊕ κ a)) ∧
  (∀ v : ∀ a, Fin (n a), joint_transcendence_witness Γ v ↔ prime_ideal_with_homogeneous_conditions Γ fun a => (v a).1) ∧ (∀ v : ∀ a, ι a × κ a, joint_transcendence_witness Γ v ↔ (joint_transcendence_witness Γ fun a => (v a).1) ∧ joint_transcendence_witness Γ fun a => (v a).2) ∧
  (∀ (w : ∀ a, Fin (n a) → ι a) i, joint_transcendence_witness Γ w → joint_transcendence_witness Γ i → joint_transcendence_witness Γ fun a => w a (i a)) ∧ (∀ v : ∀ a, ι a, joint_transcendence_witness Γ v → (joint_transcendence_witness Γ fun a => some (v a)) ∧ (joint_transcendence_witness Γ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ (joint_transcendence_witness Γ fun a => (.inr (v a) : κ a ⊕ ι a)) ∧ (∀ v', joint_transcendence_witness Γ v' → valuation_adic_condition Γ fun a => v a = v' a) ∧
    ∀ A, prime_ideal_with_homogeneous_conditions Γ A → joint_transcendence_witness Γ fun a => decode_integer_from_nat (A a) (v a)) ∧ joint_transcendence_witness Γ fun a => (none : Option (ι a))
def ackermann_growth_bounds_3 : Prop := (∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) u v, prime_ideal_with_homogeneous_conditions Γ u → prime_ideal_with_homogeneous_conditions Γ v → (∀ g : ℕ → ℕ → ℕ, Primrec₂ g → prime_ideal_with_homogeneous_conditions Γ fun a => g (u a) (v a)) ∧ (prime_ideal_with_homogeneous_conditions Γ fun a => u a ^ v a) ∧ (joint_transcendence_witness Γ fun a => (u a : ℤ)) ∧
    ∀ p, PrimrecRel p → valuation_adic_condition Γ fun a => p (u a) (v a)) ∧ (∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (z : Γ.α → ℤ), joint_transcendence_witness Γ z → prime_ideal_with_homogeneous_conditions Γ fun a => (z a).natAbs) ∧
  (∀ Γ p q, valuation_adic_condition Γ p → (valuation_adic_condition Γ fun a => ¬ p a) ∧ (valuation_adic_condition Γ q → valuation_adic_condition Γ fun a => p a ∧ q a) ∧ ∀ [DecidablePred p], prime_ideal_with_homogeneous_conditions Γ fun a => if p a then 1 else 0) ∧ (∀ Γ, prime_ideal_with_homogeneous_conditions Γ Γ.enc) ∧ fintype_indexed_property fun Γ ι =>
    (∀ g : ∀ a, ι a → ℕ, (prime_ideal_with_homogeneous_conditions (Γ.scaled_chain_ratio_function ι) fun z => g z.1 z.2) → prime_ideal_with_homogeneous_conditions Γ fun a => ∑ i, g a i) ∧ ∀ p : ∀ a, ι a → Prop, (valuation_adic_condition (Γ.scaled_chain_ratio_function ι) fun z => p z.1 z.2) → valuation_adic_condition Γ fun a => ∀ i, p a i
def complex_function_closure_properties : Prop := (∀ Γ F G, bounded_degree_condition_witness_weighted_valuation Γ F → bounded_degree_condition_witness_weighted_valuation Γ G → (formula_in_context Γ fun a => F a = G a) ∧ (bounded_degree_condition_witness_weighted_valuation Γ fun a => F a + G a) ∧ (bounded_degree_condition_witness_weighted_valuation Γ fun a => F a * G a) ∧ (bounded_degree_condition_witness_weighted_valuation Γ fun a => F a - G a) ∧
    (∀ n, prime_ideal_with_homogeneous_conditions Γ n → bounded_degree_condition_witness_weighted_valuation Γ fun a => F a ^ n a) ∧ ∀ p [DecidablePred p], formula_in_context Γ p → bounded_degree_condition_witness_weighted_valuation Γ fun a => if p a then F a else G a) ∧ (∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (z : Γ.α → ℤ), joint_transcendence_witness Γ z → bounded_degree_condition_witness_weighted_valuation Γ fun a => z a) ∧
  (∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) n, prime_ideal_with_homogeneous_conditions Γ n → bounded_degree_condition_witness_weighted_valuation Γ fun a => Γ.arr a (n a)) ∧ fintype_indexed_property fun Γ ι => ∀ x : ∀ a, ι a → ℂ, complex_family_is_encodable Γ x → (bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, x a i) ∧ (bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ i, x a i) ∧ (complex_family_is_encodable Γ fun a (o : Option (ι a)) => o.elim 1 (x a)) ∧
    (∀ (κ : Γ.α → Type) [∀ a, has_injective_code (κ a)] (y : ∀ a, κ a → ℂ), complex_family_is_encodable Γ y → complex_family_is_encodable Γ fun a => Sum.elim (x a) (y a)) ∧
    (∀ F : ∀ a, (ι a → ℂ) → ℂ, (bounded_degree_condition_witness_weighted_valuation (Γ.pi_coding ι) fun z => F z.1 z.2) → bounded_degree_condition_witness_weighted_valuation Γ fun a => F a (x a)) ∧
      ∀ (φ : ∀ a, (ι a → ℂ) → ι a → ℂ) n, (complex_family_is_encodable (Γ.pi_coding ι) fun z => φ z.1 z.2) → prime_ideal_with_homogeneous_conditions Γ n → complex_family_is_encodable Γ fun a => (φ a)^[n a] (x a)
def bounded_search_properties : Prop := fintype_indexed_property fun Γ ι => ∀ N, prime_ideal_with_homogeneous_conditions Γ N → (∀ P : Γ.α → ℕ → Prop, (formula_in_context (Γ.scaled_chain_ratio_function fun _ => ℕ) fun z => P z.1 z.2) → formula_in_context Γ fun a => ∃ n ≤ N a, P a n) ∧
  ∀ P : ∀ a, (ι a → ℤ) → Prop, (formula_in_context (Γ.scaled_chain_ratio_function fun _ => ℕ) fun z => P z.1 (decode_integer_from_nat z.2)) → formula_in_context Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ N a) ∧ P a c
def ranking_property : Prop := fintype_indexed_property fun Γ ι => (∀ N, prime_ideal_with_homogeneous_conditions Γ N → (∀ a (R : MvPolynomial (ι a) ℂ), R.totalDegree ≤ N a ↔ ∃ c : (Fin (N a) → _) → ℂ, R = mv_poly_from_option_function c) ∧
    (∀ c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ, complex_family_is_encodable Γ c → transcendence_period_bounds Γ fun a => mv_poly_from_option_function (c a)) ∧ ∀ a (T : Set (MvPolynomial (ι a) ℂ)), (∀ A ∈ T, A.totalDegree ≤ N a) →
      ∃ c : (Fin (N a) → Option (ι a)) × (Fin (N a) → Option (ι a)) → ℂ, ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (mv_poly_from_option_function fun w' => c (w, w')) = 0) ∧
  ∀ P : ∀ a, MvPolynomial (ι a) ℂ, transcendence_period_bounds Γ P → (∀ i, joint_transcendence_witness Γ i → transcendence_period_bounds Γ fun a => pderiv (i a) (P a)) ∧ (compatible_valuation_family_structure Γ fun a => {u : Unit → ℂ | ∃ m, (P a).coeff m = u ()}) ∧ formula_in_context Γ fun a => Irreducible (P a)
def bounded_minimization_computable_godel_encoding_and_encodability : Prop := ∀ (L : godel_structure) (P : ℕ × (ℕ → ℂ) → ℕ → Prop) (b : ℕ → ℕ), Primrec b → (formula_in_context ((top L).scaled_chain_ratio_function fun _ => ℕ) fun z => P z.1 z.2) → (∀ a, Monotone (P a) ∧ ∃ N, P a N) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k a, a.1 ≤ b k → P a (G k)

structure full_closure_properties_bundle : Prop where
  mor : morphism_closure_axioms
  measurable_instance : encodability_closure_axioms
  opaque_composition_claim : decidability_closure_properties_godel_encoding_and_encodability
  num : ackermann_growth_bounds_3
  cutoff_function_def : complex_function_closure_properties
  bdd : bounded_search_properties
  binomial_poly_def : ranking_property

end arithmetical_definability.evaluation_construction_data
