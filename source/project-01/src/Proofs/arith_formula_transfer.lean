import Proofs.computable_vanishing_conditions
import Proofs.galois_stabilizer_godel

private theorem eval_transfer_forward (t : number_field_discriminant_height_bounds.expr_x) : ∃ s : galois_stabilizer_arithmetic.expr_x, s.arith_term_encode = t.arith_term_encode ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [number_field_discriminant_height_bounds.expr_x.arith_term_encode, galois_stabilizer_arithmetic.expr_x.arith_term_encode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [number_field_discriminant_height_bounds.expr_x.arith_term_encode, galois_stabilizer_arithmetic.expr_x.arith_term_encode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [number_field_discriminant_height_bounds.expr_x.arith_term_encode, galois_stabilizer_arithmetic.expr_x.arith_term_encode, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [number_field_discriminant_height_bounds.expr_x.arith_term_encode, galois_stabilizer_arithmetic.expr_x.arith_term_encode, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem prime_pred_transfer (φ : number_field_discriminant_height_bounds.arith_formula) : ∃ ψ : galois_stabilizer_arithmetic.arith_formula, ψ.arith_term_encode = φ.arith_term_encode ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.truncation_cone_approximation p v ↔ φ.truncation_cone_approximation p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (eval_transfer_forward a) (eval_transfer_forward b)
    exact ⟨.eq a b, by simp only [number_field_discriminant_height_bounds.arith_formula.arith_term_encode, galois_stabilizer_arithmetic.arith_formula.arith_term_encode, h, k],
      fun _ _ _ => by simp only [number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := eval_transfer_forward a
    exact ⟨.base a, by simp only [number_field_discriminant_height_bounds.arith_formula.arith_term_encode, galois_stabilizer_arithmetic.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := eval_transfer_forward a
    exact ⟨.int a, by simp only [number_field_discriminant_height_bounds.arith_formula.arith_term_encode, galois_stabilizer_arithmetic.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [number_field_discriminant_height_bounds.arith_formula.arith_term_encode, galois_stabilizer_arithmetic.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [number_field_discriminant_height_bounds.arith_formula.arith_term_encode, galois_stabilizer_arithmetic.arith_formula.arith_term_encode, h, k],
      fun _ _ _ => by simp only [number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [number_field_discriminant_height_bounds.arith_formula.arith_term_encode, galois_stabilizer_arithmetic.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, h']⟩
  | multi_poly_index_map l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.multi_poly_index_map l a, by simp only [number_field_discriminant_height_bounds.arith_formula.arith_term_encode, galois_stabilizer_arithmetic.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, h']⟩

private theorem eval_transfer_backward (t : galois_stabilizer_arithmetic.expr_x) : ∃ s : number_field_discriminant_height_bounds.expr_x, s.arith_term_encode = t.arith_term_encode ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [galois_stabilizer_arithmetic.expr_x.arith_term_encode, number_field_discriminant_height_bounds.expr_x.arith_term_encode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [galois_stabilizer_arithmetic.expr_x.arith_term_encode, number_field_discriminant_height_bounds.expr_x.arith_term_encode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [galois_stabilizer_arithmetic.expr_x.arith_term_encode, number_field_discriminant_height_bounds.expr_x.arith_term_encode, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [galois_stabilizer_arithmetic.expr_x.arith_term_encode, number_field_discriminant_height_bounds.expr_x.arith_term_encode, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem exists_equiv_preserving_valuation (φ : galois_stabilizer_arithmetic.arith_formula) : ∃ ψ : number_field_discriminant_height_bounds.arith_formula, ψ.arith_term_encode = φ.arith_term_encode ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.truncation_cone_approximation p v ↔ φ.truncation_cone_approximation p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (eval_transfer_backward a) (eval_transfer_backward b)
    exact ⟨.eq a b, by simp only [galois_stabilizer_arithmetic.arith_formula.arith_term_encode, number_field_discriminant_height_bounds.arith_formula.arith_term_encode, h, k],
      fun _ _ _ => by simp only [galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := eval_transfer_backward a
    exact ⟨.base a, by simp only [galois_stabilizer_arithmetic.arith_formula.arith_term_encode, number_field_discriminant_height_bounds.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := eval_transfer_backward a
    exact ⟨.int a, by simp only [galois_stabilizer_arithmetic.arith_formula.arith_term_encode, number_field_discriminant_height_bounds.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [galois_stabilizer_arithmetic.arith_formula.arith_term_encode, number_field_discriminant_height_bounds.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [galois_stabilizer_arithmetic.arith_formula.arith_term_encode, number_field_discriminant_height_bounds.arith_formula.arith_term_encode, h, k],
      fun _ _ _ => by simp only [galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [galois_stabilizer_arithmetic.arith_formula.arith_term_encode, number_field_discriminant_height_bounds.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, h']⟩
  | multi_poly_index_map l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.multi_poly_index_map l a, by simp only [galois_stabilizer_arithmetic.arith_formula.arith_term_encode, number_field_discriminant_height_bounds.arith_formula.arith_term_encode, h],
      fun _ _ _ => by simp only [galois_stabilizer_arithmetic.arith_formula.truncation_cone_approximation, number_field_discriminant_height_bounds.arith_formula.truncation_cone_approximation, h']⟩

theorem number_field_discriminant_height_bounds.primcodable_structure.primcodable_implies_property [Primcodable galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic] {e : galois_stabilizer_arithmetic.valuation_transfer_main} (h : number_field_discriminant_height_bounds.primcodable_structure e) : galois_stabilizer_arithmetic.computable_ring_with_prime_decomposition e :=
  ⟨h.add, h.mul, h.sat.of_eq fun _ => exists_congr fun _ =>
    ⟨fun ⟨φ, a, b⟩ => (prime_pred_transfer φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩,
      fun ⟨φ, a, b⟩ => (exists_equiv_preserving_valuation φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩⟩⟩
