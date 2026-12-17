module

public import Proofs.signed_nat_list_polynomials

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open Primrec

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

private lemma primrec_list_all {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).all (g a) :=
  (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrec_list_any {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) :=
  (list_foldr (h := fun a p => g a p.1 || p.2) hf (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrec_list_count_p {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).countP (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.2 + 1 else p.2) hf (const 0)
    (Primrec.cond (hg.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrec_list_filter {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).filter (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.1 :: p.2 else p.2) hf (const [])
    (Primrec.cond (hg.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrec_be_eq [BEq β] [LawfulBEq β] : Primrec₂ fun a b : β => a == b := by
  classical
  exact (Primrec.eq.decide (α := β)).of_eq fun a b => by
    cases h : (a == b) <;> simp_all

private lemma primrec_list_count_kahler_differential_scheme_theory [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.count b :=
  by
  have h : Primrec fun p : List β × β => p.1.countP fun x => x == p.2 :=
    primrec_list_count_p fst ((primrec_be_eq (β := β)).comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact Primrec₂.mk (h.of_eq fun p => List.count_eq_countP.symm)

private lemma primrec_list_contains [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.contains b :=
  by
  have h : Primrec fun p : List β × β => p.1.any fun x => p.2 == x :=
    primrec_list_any fst ((primrec_be_eq (β := β)).comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine Primrec₂.mk (h.of_eq fun ⟨l, b⟩ => ?_)
  induction l with
  | nil => simp
  | cons x l ih => cases h : b == x <;> simp_all

private lemma primrec_list_erase [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.erase b := by
  have h : Primrec fun p : List β × β => p.1.foldr
      (fun x q => (x :: q.1, bif x == p.2 then q.1 else x :: q.2)) (([] : List β), ([] : List β)) :=
    list_foldr fst (const ([], []))
      (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
        (Primrec.cond (primrec_be_eq.comp (fst.comp snd) (snd.comp fst)) (fst.comp (snd.comp snd))
          (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd))))).to₂
  refine Primrec₂.mk ((snd.comp h).of_eq fun p => ?_)
  obtain ⟨l, b⟩ := p
  suffices l.foldr (fun x q => (x :: q.1, bif x == b then q.1 else x :: q.2)) ([], []) =
      (l, l.erase b) by simp only [this]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, ih, List.erase_cons]
    cases h : x == b <;> simp

private lemma primrec_list_replicate : Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  Primrec₂.mk <| (list_map (list_range.comp fst) (snd.comp₂ Primrec₂.left)).of_eq fun p => by
    simp [List.map_const']

private lemma primrec_list_zip_kahler_differential_scheme_theory [Inhabited β] [Inhabited γ] :
    Primrec₂ fun (l : List β) (m : List γ) => l.zip m := by
  have h : Primrec fun p : List β × List γ => (List.range (min p.1.length p.2.length)).map
      fun i => (p.1.getI i, p.2.getI i) :=
    list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
      (pair (list_getI.comp (fst.comp fst) snd) (list_getI.comp (snd.comp fst) snd)).to₂
  refine Primrec₂.mk (h.of_eq fun p => ?_)
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_left _ _)),
      List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_right _ _))]

private lemma primrec_list_zip_idx [Inhabited β] : Primrec fun l : List β => l.zipIdx :=
  (primrec_list_zip_kahler_differential_scheme_theory.comp Primrec.id (list_range.comp list_length)).of_eq fun l => by
    simp [List.zipIdx_eq_zip_range', List.range_eq_range']

private lemma primrec_list_zip_with [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    {h : α → β → γ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => List.zipWith (h a) (f a) (g a) :=
  (list_map (primrec_list_zip_kahler_differential_scheme_theory.comp hf hg) hh).of_eq fun a => by
    generalize f a = l
    generalize g a = m
    induction l generalizing m with
    | nil => simp
    | cons x l ih => cases m <;> simp [ih]

private lemma primrec_list_sections : Primrec fun L : List (List β) => L.sections :=
  (list_foldr (h := fun _ p => p.2.flatMap fun s => p.1.map fun b => b :: s) Primrec.id
    (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).to₂).to₂).of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [id] at ih ⊢; simp_all [List.sections]

private lemma primrec_list_is_perm : Primrec₂ fun l m : List ℕ => l.isPerm m := by
  have h : Primrec₂ fun l m : List ℕ => (l ++ m).all fun x => l.count x == m.count x :=
    primrec_list_all (list_append.comp fst snd) (primrec_be_eq.comp₂
      (primrec_list_count_kahler_differential_scheme_theory.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (primrec_list_count_kahler_differential_scheme_theory.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right))
  refine h.of_eq fun l m => ?_
  rw [Bool.eq_iff_iff, List.isPerm_iff, List.perm_iff_count]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro H a
    by_cases ha : a ∈ l ++ m
    · exact H a ha
    · simp only [List.mem_append, not_or] at ha
      rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]
  · exact fun H a _ => H a


private lemma primrec_bool_list_xor_append :
    Primrec₂ fun m m' : Bool × List ℕ => (xor m.1 m'.1, m.2 ++ m'.2) :=
  Primrec₂.mk <| pair ((dom_bool₂ xor).comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))

private lemma neg_mul_signed_nat_list_is_primitive_recursive : Primrec₂ signed_nat_list.sub_2 := by
  have h : Primrec fun p : signed_nat_list × signed_nat_list => p.1 ++ p.2.map fun m => (!m.1, m.2) :=
    list_append.comp fst (list_map snd (pair (Primrec.not.comp (fst.comp snd))
      (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_mul_kahler_differential_scheme_theory : Primrec₂ signed_nat_list.mul := by
  have h : Primrec fun p : signed_nat_list × signed_nat_list =>
      p.1.flatMap fun m => p.2.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2) :=
    list_flatMap fst (list_map (snd.comp fst) (primrec_bool_list_xor_append.comp (snd.comp fst) snd).to₂).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma expand_by_count_is_primitive_recursive : Primrec₂ signed_nat_list.expand_by_count := by
  have h : Primrec fun x : ℕ × signed_nat_list =>
      x.2.flatMap fun m => List.replicate (m.2.count x.1) (m.1, m.2.erase x.1) :=
    list_flatMap snd (primrec_list_replicate.comp (primrec_list_count_kahler_differential_scheme_theory.comp (snd.comp snd) (fst.comp fst))
      (pair (fst.comp snd) (primrec_list_erase.comp (snd.comp snd) (fst.comp fst)))).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma mul_polynomials_is_primrec : Primrec₂ signed_nat_list.mul_polynomials_signed_list_polynomial_verification := by
  have h : Primrec fun x : List signed_nat_list × List signed_nat_list => (List.zipWith signed_nat_list.mul x.1 x.2).flatten :=
    list_flatten.comp (primrec_list_zip_with (h := fun _ => signed_nat_list.mul) fst snd
      (primrec_mul_kahler_differential_scheme_theory.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma is_valid_partition_is_primrec : Primrec signed_nat_list.is_valid_partition := by
  have h : Primrec fun p : signed_nat_list => p.all fun m =>
      p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2 :=
    primrec_list_all .id (primrec_be_eq.comp
      (primrec_list_count_p fst (Primrec.and.comp (fst.comp snd)
        (primrec_list_is_perm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)
      (primrec_list_count_p fst (Primrec.and.comp (Primrec.not.comp (fst.comp snd))
        (primrec_list_is_perm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)).to₂
  exact h.of_eq fun _ => rfl

private lemma eval_poly_at_nat_list_is_primrec : Primrec fun x : ℕ × List ℕ × signed_nat_list => x.2.2.bounded_by_signed_list_polynomial_verification x.1 x.2.1 := by
  have h : Primrec fun x : ℕ × List ℕ × signed_nat_list =>
      x.2.2.all fun m => m.2.all fun i => decide (i < x.1) || x.2.1.contains i :=
    primrec_list_all (snd.comp snd) (primrec_list_all (snd.comp snd) (Primrec.or.comp
      (nat_lt.decide.comp snd (fst.comp (fst.comp fst)))
      (primrec_list_contains.comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂).to₂
  exact h.of_eq fun _ => rfl

private lemma is_witness_is_primrec : Primrec₂ signed_nat_list.is_witness := by
  have h : Primrec fun x : ℕ × signed_nat_list => x.2.bounded_by_signed_list_polynomial_verification x.1 [] && !x.2.is_valid_partition :=
    Primrec.and.comp (eval_poly_at_nat_list_is_primrec.comp (pair fst (pair (const []) snd)))
      (Primrec.not.comp (is_valid_partition_is_primrec.comp snd))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma exists_element_with_prescribed_order_is_primrec : Primrec₂ signed_nat_list.pad_with_N := by
  have h : Primrec fun x : ℕ × List signed_nat_list => (false, List.replicate x.2.length x.1) ::
      x.2.zipIdx.flatMap fun c => c.1.map fun m =>
        (m.1, m.2.filter (fun i => decide (i < x.1)) ++ List.replicate c.2 x.1) :=
    list_cons.comp (pair (const false) (primrec_list_replicate.comp (list_length.comp snd) fst))
      (list_flatMap (primrec_list_zip_idx.comp snd) (list_map (fst.comp snd) (pair (fst.comp snd)
        (list_append.comp
          (primrec_list_filter (snd.comp snd)
            (nat_lt.decide.comp snd (fst.comp (fst.comp (fst.comp fst)))).to₂)
          (primrec_list_replicate.comp (snd.comp (snd.comp fst)) (fst.comp (fst.comp fst))))).to₂).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private instance config_type_is_primcodable : Primcodable config_clause_construction := inferInstance

private instance problem_type_is_primcodable : Primcodable problem_type := inferInstance

private lemma all_elements_on_config_is_primrec : Primrec config_clause_construction.all_elements :=
  (list_append.comp fst (fst.comp snd)).of_eq fun _ => rfl

private lemma build_cover_from_config_is_primrec : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.config_valid_config_clause_construction x.2.1 x.2.2 := by
  have option_elim_selector : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.1 := fst.comp (snd.comp fst)
  have perm_cond_apply : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have pj : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have pt : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have poly_grade : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.all_elements := all_elements_on_config_is_primrec.comp fst
  have pa : Primrec fun x : config_clause_construction × ℕ × ℕ => x.2.1 := fst.comp snd
  have transform_neg_I_smul_composition : Primrec fun x : config_clause_construction × ℕ × ℕ => x.2.2 := snd.comp snd
  have c1 : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.1.length + x.2.1 == x.2.2 :=
    primrec_be_eq.comp (nat_add.comp (list_length.comp (fst.comp fst)) pa) transform_neg_I_smul_composition
  have c2 : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.1.length == x.1.2.1.length :=
    primrec_be_eq.comp (list_length.comp perm_cond_apply) (list_length.comp option_elim_selector)
  have matrix_divisibility_implies_subspace_preservation : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.2.1.length == x.1.2.1.length :=
    primrec_be_eq.comp (list_length.comp pj) (list_length.comp option_elim_selector)
  have four_element_fin_vector : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.2.2.length == x.2.2 + 1 :=
    primrec_be_eq.comp (list_length.comp pt) (succ.comp transform_neg_I_smul_composition)
  have shifted_cl_index : Primrec fun x : config_clause_construction × ℕ × ℕ =>
      x.1.all_elements.all fun i => decide (x.2.2 < i) && x.1.all_elements.count i == 1 :=
    primrec_list_all poly_grade (Primrec.and.comp (nat_lt.decide.comp (transform_neg_I_smul_composition.comp fst) snd)
      (primrec_be_eq.comp (primrec_list_count_kahler_differential_scheme_theory.comp (poly_grade.comp fst) snd) (const 1))).to₂
  have main_result_49 : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.1.all (signed_nat_list.bounded_by_signed_list_polynomial_verification x.2.1 x.1.all_elements) :=
    primrec_list_all perm_cond_apply (eval_poly_at_nat_list_is_primrec.comp (pair (pa.comp fst) (pair (poly_grade.comp fst) snd))).to₂
  have main_classification_result : Primrec fun x : config_clause_construction × ℕ × ℕ =>
      x.1.2.2.2.1.all fun c => c.all (signed_nat_list.bounded_by_signed_list_polynomial_verification x.2.1 x.1.all_elements) :=
    primrec_list_all pj (primrec_list_all snd (eval_poly_at_nat_list_is_primrec.comp
      (pair (pa.comp (fst.comp fst)) (pair (poly_grade.comp (fst.comp fst)) snd))).to₂).to₂
  have secondary_classification_result : Primrec fun x : config_clause_construction × ℕ × ℕ => x.1.2.2.2.2.all fun t =>
      x.1.all_elements.contains t.1 && x.1.all_elements.contains t.2.1 && x.1.all_elements.contains t.2.2 :=
    primrec_list_all pt (Primrec.and.comp (Primrec.and.comp
      (primrec_list_contains.comp (poly_grade.comp fst) (fst.comp snd))
      (primrec_list_contains.comp (poly_grade.comp fst) (fst.comp (snd.comp snd))))
      (primrec_list_contains.comp (poly_grade.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) matrix_divisibility_implies_subspace_preservation) four_element_fin_vector) shifted_cl_index) main_result_49) main_classification_result) secondary_classification_result).of_eq
    fun _ => rfl

private lemma build_clauses_on_config_is_primrec : Primrec config_clause_construction.clauses_list := by
  have option_elim_selector : Primrec fun C : config_clause_construction => C.2.1 := fst.comp snd
  have perm_cond_apply : Primrec fun C : config_clause_construction => C.2.2.1 := fst.comp (snd.comp snd)
  have pj : Primrec fun C : config_clause_construction => C.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have pt : Primrec fun C : config_clause_construction => C.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun C : config_clause_construction =>
      C.all_elements.map fun i => ([(false, [i, i + 1]), (true, [])] : signed_nat_list) :=
    list_map all_elements_on_config_is_primrec (list_cons.comp (pair (const false)
      (list_cons.comp snd (list_cons.comp (succ.comp snd) (const []))))
      (const [(true, [])])).to₂
  have hD : Primrec fun C : config_clause_construction =>
      C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
        (signed_nat_list.mul_polynomials_signed_list_polynomial_verification (C.2.1.map fun l => r.1.expand_by_count l) c.1).sub_2
          (if r.2 = c.2 then [(false, [])] else []) :=
    list_flatMap (primrec_list_zip_idx.comp perm_cond_apply) (list_map (primrec_list_zip_idx.comp (pj.comp fst))
      (neg_mul_signed_nat_list_is_primitive_recursive.comp
        (mul_polynomials_is_primrec.comp (list_map (option_elim_selector.comp (fst.comp fst))
          (expand_by_count_is_primitive_recursive.comp snd (fst.comp (snd.comp (fst.comp fst)))).to₂) (fst.comp snd))
        (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (snd.comp snd))
          (const [(false, [])]) (const []))).to₂).to₂
  have hE : Primrec fun C : config_clause_construction => C.2.2.2.2.zipIdx.map fun t =>
      ([(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])] : signed_nat_list) :=
    list_map (primrec_list_zip_idx.comp pt) (list_cons.comp
      (pair (const false) (list_cons.comp (fst.comp (snd.comp (fst.comp snd)))
        (list_cons.comp (snd.comp snd) (const []))))
      (list_cons.comp (pair (const true) (list_cons.comp (fst.comp (fst.comp snd)) (const [])))
        (list_cons.comp (pair (const false)
          (list_cons.comp (snd.comp (snd.comp (fst.comp snd))) (const []))) (const [])))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hA perm_cond_apply) hD) hE).of_eq fun _ => rfl

private lemma primrec_equations : Primrec fun x : problem_type × ℕ => x.1.equations x.2 := by
  have h : Primrec fun x : problem_type × ℕ => x.1.1 :: x.1.2.1.zipIdx.map fun d =>
      (d.1.1.mul [(false, [x.2 + 1 + d.2])]).sub_2 d.1.2 :=
    list_cons.comp (fst.comp fst) (list_map (primrec_list_zip_idx.comp (fst.comp (snd.comp fst)))
      (neg_mul_signed_nat_list_is_primitive_recursive.comp (primrec_mul_kahler_differential_scheme_theory.comp (fst.comp (fst.comp snd))
        (list_cons.comp (pair (const false) (list_cons.comp
          (nat_add.comp (succ.comp (snd.comp fst)) (snd.comp snd)) (const []))) (const [])))
        (snd.comp (fst.comp snd))).to₂)
  exact h.of_eq fun _ => rfl

private lemma sections_list_on_problem_is_primrec : Primrec problem_type.sections_list := by
  have h : Primrec fun P : problem_type => (P.2.2.1.map fun C => C.all_elements.map (· + 1)).sections :=
    primrec_list_sections.comp (list_map (fst.comp (snd.comp snd))
      (list_map (all_elements_on_config_is_primrec.comp snd) (succ.comp snd).to₂).to₂)
  exact h.of_eq fun _ => rfl

private lemma build_clauses_on_problem_is_primrec : Primrec problem_type.clauses_list := by
  have h : Primrec fun P : problem_type => P.2.2.1.flatMap config_clause_construction.clauses_list ++
      P.2.2.2.1.map fun c => c.1.sub_2 c.2 :=
    list_append.comp (list_flatMap (fst.comp (snd.comp snd)) (build_clauses_on_config_is_primrec.comp snd).to₂)
      (list_map (fst.comp (snd.comp (snd.comp snd)))
        (neg_mul_signed_nat_list_is_primitive_recursive.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrec_check : Primrec fun x : problem_type × ℕ × ℕ => x.1.check x.2.1 x.2.2 := by
  have pa : Primrec fun x : problem_type × ℕ × ℕ => x.2.1 := fst.comp snd
  have transform_neg_I_smul_composition : Primrec fun x : problem_type × ℕ × ℕ => x.2.2 := snd.comp snd
  have pE : Primrec fun x : problem_type × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have h_local : Primrec fun x : problem_type × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have weierstrass_rhs_toK : Primrec fun x : problem_type × ℕ × ℕ => x.1.sections_list := sections_list_on_problem_is_primrec.comp fst
  have graph_subalgebra : Primrec fun x : problem_type × ℕ × ℕ => x.1.clauses_list := build_clauses_on_problem_is_primrec.comp fst
  have d1 : Primrec fun x : problem_type × ℕ × ℕ => x.1.1.bounded_by_signed_list_polynomial_verification (x.2.2 + 1) [] :=
    eval_poly_at_nat_list_is_primrec.comp (pair (succ.comp transform_neg_I_smul_composition) (pair (const []) (fst.comp fst)))
  have d2 : Primrec fun x : problem_type × ℕ × ℕ =>
      x.1.2.1.all fun d => d.1.is_witness x.2.2 && d.2.bounded_by_signed_list_polynomial_verification (x.2.2 + 1) [] :=
    primrec_list_all (fst.comp (snd.comp fst)) (Primrec.and.comp
      (is_witness_is_primrec.comp (transform_neg_I_smul_composition.comp fst) (fst.comp snd))
      (eval_poly_at_nat_list_is_primrec.comp (pair (succ.comp (transform_neg_I_smul_composition.comp fst)) (pair (const []) (snd.comp snd))))).to₂
  have d3 : Primrec fun x : problem_type × ℕ × ℕ => x.1.2.2.1.all (·.config_valid_config_clause_construction x.2.1 x.2.2) :=
    primrec_list_all (fst.comp (snd.comp (snd.comp fst)))
      (build_cover_from_config_is_primrec.comp (pair snd (pair (pa.comp fst) (transform_neg_I_smul_composition.comp fst)))).to₂
  have two_le_W3_two_pow_2 : Primrec fun x : problem_type × ℕ × ℕ => x.1.2.2.2.1.length == x.1.sections_list.length :=
    primrec_be_eq.comp (list_length.comp pE) (list_length.comp weierstrass_rhs_toK)
  have complex_sum_le : Primrec fun x : problem_type × ℕ × ℕ => (x.1.2.2.2.1.zip x.1.sections_list).all fun c =>
      c.1.1.is_witness x.2.1 && c.1.2.bounded_by_signed_list_polynomial_verification x.2.1 c.2 && c.1.2.all fun m => m.2.any (x.2.1 ≤ ·) :=
    primrec_list_all (primrec_list_zip_kahler_differential_scheme_theory.comp pE weierstrass_rhs_toK) (Primrec.and.comp (Primrec.and.comp
      (is_witness_is_primrec.comp (pa.comp fst) (fst.comp (fst.comp snd)))
      (eval_poly_at_nat_list_is_primrec.comp (pair (pa.comp fst) (pair (snd.comp snd) (snd.comp (fst.comp snd))))))
      (primrec_list_all (snd.comp (fst.comp snd)) (primrec_list_any (snd.comp snd)
        (nat_le.decide.comp (pa.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)).to₂
  have derivation_six_is_zero : Primrec fun x : problem_type × ℕ × ℕ => x.1.2.2.2.2.length == x.1.clauses_list.length :=
    primrec_be_eq.comp (list_length.comp h_local) (list_length.comp graph_subalgebra)
  have h_derivation_bound : Primrec fun x : problem_type × ℕ × ℕ => (x.1.2.2.2.2.zip x.1.clauses_list).all fun q =>
      q.1.1.is_witness x.2.2 &&
        ((q.1.1.mul q.2).sub_2 (signed_nat_list.mul_polynomials_signed_list_polynomial_verification q.1.2 (x.1.equations x.2.2))).is_valid_partition :=
    primrec_list_all (primrec_list_zip_kahler_differential_scheme_theory.comp h_local graph_subalgebra) (Primrec.and.comp
      (is_witness_is_primrec.comp (transform_neg_I_smul_composition.comp fst) (fst.comp (fst.comp snd)))
      (is_valid_partition_is_primrec.comp (neg_mul_signed_nat_list_is_primitive_recursive.comp (primrec_mul_kahler_differential_scheme_theory.comp (fst.comp (fst.comp snd))
        (snd.comp snd)) (mul_polynomials_is_primrec.comp (snd.comp (fst.comp snd))
          (primrec_equations.comp (pair (fst.comp fst) (transform_neg_I_smul_composition.comp fst))))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp d1 d2) d3) two_le_W3_two_pow_2) complex_sum_le) derivation_six_is_zero) h_derivation_bound).of_eq fun _ => rfl

private lemma primrec_opaque : Primrec₂ check_candidate := by
  have p1 : Primrec fun x : (ℕ × ℕ × List signed_nat_list) × List problem_type => x.1.1 := fst.comp fst
  have transform_neg_I_smul_composition : Primrec fun x : (ℕ × ℕ × List signed_nat_list) × List problem_type => x.1.1 + x.1.2.1 :=
    nat_add.comp p1 (fst.comp (snd.comp fst))
  have h : Primrec fun x : (ℕ × ℕ × List signed_nat_list) × List problem_type =>
      ((signed_nat_list.pad_with_N (x.1.1 + x.1.2.1) x.1.2.2).sub_2
        (x.2.foldr (fun P q => P.1.mul q) [(false, [])])).is_valid_partition &&
        x.2.all (·.check x.1.1 (x.1.1 + x.1.2.1)) :=
    Primrec.and.comp (is_valid_partition_is_primrec.comp (neg_mul_signed_nat_list_is_primitive_recursive.comp
      (exists_element_with_prescribed_order_is_primrec.comp transform_neg_I_smul_composition (snd.comp (snd.comp fst)))
      (list_foldr snd (const [(false, [])])
        (primrec_mul_kahler_differential_scheme_theory.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂)))
      (primrec_list_all snd (primrec_check.comp (pair snd (pair (p1.comp fst) (transform_neg_I_smul_composition.comp fst)))).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

theorem search_is_primitive_recursive_kahler_differential_scheme_theory_3 : search_is_primitive_recursive_kahler_differential_scheme_theory_2 := by
  have h := option_casesOn (Primrec.decode (α := ℕ × ℕ × List signed_nat_list) |>.comp fst) (const true)
    (option_casesOn (Primrec.decode₂ (α := List problem_type) |>.comp (snd.comp fst)) (const false)
      (primrec_opaque.comp (snd.comp fst) snd).to₂).to₂
  refine Primrec₂.mk (h.of_eq fun x => ?_)
  unfold check_decode_match
  dsimp only
  cases (Encodable.decode x.1 : Option (ℕ × ℕ × List signed_nat_list)) <;>
    cases Encodable.decode₂ (List problem_type) x.2 <;> rfl

end bounded_height_framework.V.extended_scheme_height_properties
