import Proofs.re_pred_closure

namespace number_field_discriminant_height_bounds

open Height Polynomial

section
variable {Ω : Type} [Field Ω]

def stabilizer_of_fixed_point (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end

abbrev algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure ℚ

abbrev field_structure_def := IntermediateField ℚ algebraic_closure_Q_galois_stabilizer_arithmetic

noncomputable abbrev stabilizer_of_intermediate_field (k : field_structure_def) := stabilizer_of_fixed_point (k : Set algebraic_closure_Q_galois_stabilizer_arithmetic)

def p_adic_power_condition {p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (q : ℕ) (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

inductive expr_x
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : expr_x)
  | mul (a b : expr_x)
  | neg (a : expr_x)
  | inv (a : expr_x)

inductive arith_formula
  | eq (a b : expr_x)
  | base (a : expr_x)
  | int (a : expr_x)
  | not (φ : arith_formula)
  | and (φ ψ : arith_formula)
  | ex (φ : arith_formula)
  | multi_poly_index_map (l : List ℕ) (φ : arith_formula)

def expr_x.arith_term_encode : expr_x → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.arith_term_encode b.arith_term_encode)
  | mul a b => Nat.pair 3 (Nat.pair a.arith_term_encode b.arith_term_encode)
  | neg a => Nat.pair 4 a.arith_term_encode
  | inv a => Nat.pair 5 a.arith_term_encode

def arith_formula.arith_term_encode : arith_formula → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.arith_term_encode b.arith_term_encode)
  | base a => Nat.pair 1 a.arith_term_encode
  | int a => Nat.pair 2 a.arith_term_encode
  | not φ => Nat.pair 3 φ.arith_term_encode
  | and φ ψ => Nat.pair 4 (Nat.pair φ.arith_term_encode ψ.arith_term_encode)
  | ex φ => Nat.pair 5 φ.arith_term_encode
  | multi_poly_index_map l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.arith_term_encode)

def expr_x.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : expr_x → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def arith_formula.truncation_cone_approximation (p : ℕ) [Fact p.Prime] : arith_formula → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.truncation_cone_approximation p v
  | and φ ψ, v => φ.truncation_cone_approximation p v ∧ ψ.truncation_cone_approximation p v
  | ex φ, v => ∃ x, φ.truncation_cone_approximation p fun i => Nat.casesOn i x v
  | multi_poly_index_map l φ, v => φ.truncation_cone_approximation p fun i => v (l.getD i 0)

abbrev valuation_transfer_main := ∀ (p : ℕ) [Fact p.Prime], algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p

structure primcodable_structure [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (e : valuation_transfer_main) : Prop where
  add : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a + b
  mul : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b
  conj : ComputablePred fun x : List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, x.1.map g = x.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ (_ : Fact x.1.1.Prime) (φ : arith_formula),
    φ.arith_term_encode = x.1.2 ∧ φ.truncation_cone_approximation x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def noncontracting_embedding (b : ℕ) : Set algebraic_closure_Q_galois_stabilizer_arithmetic :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

noncomputable abbrev gen (α : algebraic_closure_Q_galois_stabilizer_arithmetic) : field_structure_def := IntermediateField.adjoin ℚ {α}

instance (α : algebraic_closure_Q_galois_stabilizer_arithmetic) : NumberField (gen α) where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral

def arith_formula_definable {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → arith_formula, Computable (fun a => (φ a).arith_term_encode) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).truncation_cone_approximation p v

end number_field_discriminant_height_bounds

namespace number_field_discriminant_height_bounds.prime_ideal_containment_set

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem computable_choice {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computable_pred_exists_mem_list_computable_function_closure_5 (r := fun (x : α × ℕ) b => r x.1 b) (computable_pred_comp_computable_function_closure_5 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class computable_ring [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] : Prop where
  add : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a + b
  mul : Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

theorem _root_.number_field_discriminant_height_bounds.primcodable_structure.computable_ring_of_prime_decomp {e : valuation_transfer_main} (he : primcodable_structure e) : computable_ring := ⟨he.add, he.mul⟩

variable [computable_ring] {f g : α → algebraic_closure_Q_galois_stabilizer_arithmetic}

@[fun_prop] theorem computable_add_computable_function_closure_2_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  computable_ring.add.comp hf hg

@[fun_prop] theorem computable_mul_computable_function_closure_2_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  computable_ring.mul.comp hf hg

@[fun_prop] theorem neg_log_derivative_valuation_pairs (hf : Computable f) : Computable fun a => -f a :=
  (computable_mul_computable_function_closure_2_3 (const (-1)) hf).of_eq fun _ => by simp

@[fun_prop] theorem computable_sub_computable_function_closure_5_4 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (computable_add_computable_function_closure_2_3 hf (neg_log_derivative_valuation_pairs hg)).of_eq fun _ => by ring

@[fun_prop] theorem computable_inv_computable_function_closure_2 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := computable_choice (r := fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computable_pred_or_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))
      (computable_pred_and_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_div_computable_function_closure_5_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (computable_mul_computable_function_closure_2_3 hf (computable_inv_computable_function_closure_2 hg)).of_eq fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem computable_pow_computable_function_closure_2_3 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computable_nat_cast_computable_function_closure_5 {n : α → ℕ} (hn : Computable n) : Computable fun a => (n a : algebraic_closure_Q_galois_stabilizer_arithmetic) :=
  (iterate (h := fun _ (x : algebraic_closure_Q_galois_stabilizer_arithmetic) => 1 + x) (by fun_prop) hn (const 0)).of_eq fun a => by simp

@[fun_prop] theorem computable_int_cast_computable_function_closure_5_3 {n : α → ℤ} (hn : Computable n) : Computable fun a => (n a : algebraic_closure_Q_galois_stabilizer_arithmetic) :=
  (computable_sub_computable_function_closure_5_4 (computable_nat_cast_computable_function_closure_5 (primrec_int_toNat hn)) (computable_nat_cast_computable_function_closure_5 (primrec_int_toNat (computable_int_neg hn)))).of_eq fun a => by
    have := congrArg (Int.cast : ℤ → algebraic_closure_Q_galois_stabilizer_arithmetic) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

@[fun_prop] theorem computable_list_sum_computable_function_closure_2 {l : α → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

@[fun_prop] theorem computable_list_prod_computable_function_closure_5 {l : α → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hl : Computable l) : Computable fun a => (l a).prod :=
  (foldr hl (h := fun _ b s => b * s) (s := fun _ => 1) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

open Classical in
noncomputable def lookup_at_index (root_in_subfield ws : List algebraic_closure_Q_galois_stabilizer_arithmetic) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic := ws.getD (root_in_subfield.idxOf z) 0

omit [computable_ring] in
@[fun_prop] theorem lookup_computable {root_in_subfield ws : α → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hz : Computable root_in_subfield) (hw : Computable ws)
    (hf : Computable f) : Computable fun a => lookup_at_index (root_in_subfield a) (ws a) (f a) := by
  classical
  exact computable_list_getD_computable_function_closure_5 hw (by convert computable_list_idxOf hz hf) (const 0)

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem lookup_map_eq_apply {root_in_subfield : List algebraic_closure_Q_galois_stabilizer_arithmetic} (σ : algebraic_closure_Q_galois_stabilizer_arithmetic → algebraic_closure_Q_galois_stabilizer_arithmetic) {z : algebraic_closure_Q_galois_stabilizer_arithmetic} (h : z ∈ root_in_subfield) :
    lookup_at_index root_in_subfield (root_in_subfield.map σ) z = σ z := by
  classical
  have := List.idxOf_lt_length_iff.2 h
  unfold lookup_at_index
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem embeddings_differ_by_ring_aut {p : ℕ} [Fact p.Prime] (e e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) :
    ∃ σ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, e' = e.comp (σ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ algebraic_closure_Q_galois_stabilizer_arithmetic (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] PadicAlgCl p := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic).toRingEquiv, RingHom.ext fun z =>
    (φ.restrictNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic z).symm⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem mem_stab_iff_fixes {α : algebraic_closure_Q_galois_stabilizer_arithmetic} {g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic} : g ∈ stabilizer_of_intermediate_field (gen α) ↔ g α = α := by
  refine ⟨fun h => h α (IntermediateField.mem_adjoin_simple_self ℚ α), fun h z hz => ?_⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem bound_set_monotone {a b : ℕ} (h : a ≤ b) : noncontracting_embedding a ⊆ noncontracting_embedding b :=
  fun _ ⟨g, h0, h1, h2, h3⟩ => ⟨g, h0, h1.trans h, fun i => (h2 i).trans h, h3⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem bound_set_stable_under_aut {b : ℕ} {z : algebraic_closure_Q_galois_stabilizer_arithmetic} (σ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (h : z ∈ noncontracting_embedding b) : σ z ∈ noncontracting_embedding b := by
  obtain ⟨g, h0, h1, h2, h3⟩ := h
  refine ⟨g, h0, h1, h2, ?_⟩
  have := Polynomial.hom_eval₂ g (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic) (σ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) z
  rw [← Polynomial.aeval_def, h3, map_zero, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic)]
    at this
  exact this.symm

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem minpoly_degree_bounded {b p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) {z : algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : z ∈ noncontracting_embedding b) : (minpoly ℚ_[p] (e z)).natDegree ≤ b := by
  obtain ⟨g, h0, h1, -, h3⟩ := h
  have h4 : g.map (algebraMap ℤ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ_[p]).injective_int).2 h0
  have h5 : Polynomial.aeval (e z) (g.map (algebraMap ℤ ℚ_[p])) = 0 := by
    have := Polynomial.hom_eval₂ g (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic) e z
    rw [← Polynomial.aeval_def, h3, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, this]
    congr 1
    exact RingHom.ext_int _ _
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h5) h4).trans
    (Polynomial.natDegree_map_le.trans h1)

end number_field_discriminant_height_bounds.prime_ideal_containment_set

namespace number_field_discriminant_height_bounds

def prime_witness_computable_pred : Prop :=
  ComputablePred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : arith_formula),
    φ.arith_term_encode = x.2 ∧ φ.truncation_cone_approximation x.1 fun _ => 0

def list_aut_equiv_computable_pred [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] : Prop :=
  ComputablePred fun x : List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, x.1.map g = x.2

def eval_witness_computable_pred [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (e : valuation_transfer_main) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ (_ : Fact x.1.1.Prime) (φ : arith_formula),
    φ.arith_term_encode = x.1.2 ∧ φ.truncation_cone_approximation x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def aut_eval_witness_computable_pred [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (e : valuation_transfer_main) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic), p_adic_power_condition (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2

end number_field_discriminant_height_bounds

namespace number_field_discriminant_height_bounds

open Polynomial

def arith_formula.representable {Ω : Type} [Field Ω] (P O : Set Ω) : arith_formula → (ℕ → Ω) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => a.eval v ∈ P
  | int a, v => a.eval v ∈ O
  | not φ, v => ¬ φ.representable P O v
  | and φ ψ, v => φ.representable P O v ∧ ψ.representable P O v
  | ex φ, v => ∃ x, φ.representable P O fun i => Nat.casesOn i x v
  | multi_poly_index_map l φ, v => φ.representable P O fun i => v (l.getD i 0)

section
variable {K K' : Type} [Field K] [Field K']

structure henselian_valuation_ring (p : ℕ) (O : ValuationSubring K) : Prop where
  char : CharZero K
  proper : (p : K)⁻¹ ∉ O
  residue : ∀ x ∈ O, ∃ a : ℕ, a < p ∧ ∃ y ∈ O, x = (a : K) + p * y
  group : ∀ n : ℕ, ∀ x : K, ∃ i ≤ n, ∃ y : K,
    O.valuation x = O.valuation ((p : K) ^ i * y ^ (n + 1))
  root : ∀ f : K[X], (∀ i, f.coeff i ∈ O) → O.valuation (f.coeff 0) < 1 →
    O.valuation (f.coeff 1) = 1 → ∃ b, O.valuation b < 1 ∧ f.eval b = 0

def tarski_check_condition (O : ValuationSubring K) : Prop :=
  ∀ (g h : ℕ → K[X]) (n : ℕ → ℕ) (c : ℕ → K),
    (∀ m, ∃ x, ∀ i < m, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) →
    ∃ x, ∀ i, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x

structure elementary_equivalence (O : ValuationSubring K) (O' : ValuationSubring K') {k : Type} [Field k]
    (f : k →+* K) (f' : k →+* K') : Prop where
  int : ∀ x, f x ∈ O ↔ f' x ∈ O'
  pow : ∀ (n : ℕ) x, (∃ y, y ^ n = f x) ↔ ∃ y, y ^ n = f' x

end

variable {Ω : Type} [Field Ω]

def entropy_axioms_full (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ henselian_valuation_ring p O'

def is_pseudo_algebraically_closed_with_transcendence (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ henselian_valuation_ring p O' ∧ tarski_check_condition O' ∧
      ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x

end number_field_discriminant_height_bounds

namespace number_field_discriminant_height_bounds.recursively_enumerable_predicates_2

open prime_ideal_containment_set

macro "h_aux_7" : tactic => `(tactic| repeat' first
  | (with_reducible show Computable _); fun_prop
  | with_reducible first
    | assumption
    | refine computable_pred_and_computable_function_closure_5 ?_ ?_ | refine computable_pred_or_computable_function_closure_5 ?_ ?_ | refine computable_pred_iff_computable_function_closure_5 ?_ ?_ | refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ ?_
    | refine computable_pred_exists_mem_list_computable_function_closure_5 ?_ ?_ | refine ComputablePred.not ?_ | refine computable_pred_imp_computable_function_closure_5 ?_ ?_ | refine computable_pred_mem_list ?_ ?_
    | refine computable_pred_nat_le_computable_function_closure_5 ?_ ?_ | refine computable_pred_nat_lt_computable_function_closure_5 ?_ ?_ | refine computable_pred_nat_dvd ?_ ?_ | refine computable_pred_int_dvd ?_ ?_
    | refine computable_pred_prime ?_ | refine computable_pred_eq_computable_function_closure_5 ?_ ?_ | refine computable_pred_finite_forall_computable_function_closure_5 fun _ => ?_)

end number_field_discriminant_height_bounds.recursively_enumerable_predicates_2
