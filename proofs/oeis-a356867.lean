import OMAStatements.S_oeis_a356867

open OMA.S_oeis_a356867

theorem OMA.A356867.log_eq {m k : ℕ} (hk : k < 3 ^ m) : Nat.log 3 (3 ^ m + k) = m := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩), pow_succ]
  constructor <;> omega

theorem OMA.A356867.sub_lt (n : ℕ) (hn : 1 ≤ n) : n - 3 ^ Nat.log 3 n < n := by
  have : 0 < 3 ^ Nat.log 3 n := by positivity
  omega

theorem OMA.A356867.pos (f : ℕ → ℕ) (hf : Rule f) : ∀ n, 1 ≤ n → 1 ≤ f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hk : n - 3 ^ Nat.log 3 n = 0
    · rw [(hf n hn).1 hk]; exact hn
    · obtain ⟨⟨p, hp, -, hx⟩, -⟩ := ((hf n hn).2 (by omega)).1
      have h1 := ih _ (OMA.A356867.sub_lt n hn) (by omega)
      rw [hx]
      have := hp.two_le
      nlinarith

theorem OMA.A356867.ne_of_lt (f : ℕ → ℕ) (hf : Rule f) :
    ∀ i j, 1 ≤ i → i < j → f i ≠ f j := by
  intro i j hi hij
  have hj : 1 ≤ j := by omega
  by_cases hkj : j - 3 ^ Nat.log 3 j = 0
  · have hfj := (hf j hj).1 hkj
    have hj3 : j = 3 ^ Nat.log 3 j := by
      have := Nat.pow_log_le_self 3 (show j ≠ 0 by omega); omega
    intro hfij
    by_cases hki : i - 3 ^ Nat.log 3 i = 0
    · rw [(hf i hi).1 hki, hfj] at hfij; omega
    · obtain ⟨⟨p, hp, hp3, hx⟩, -⟩ := ((hf i hi).2 (by omega)).1
      have hdvd : p ∣ 3 ^ Nat.log 3 j := by
        rw [← hj3, ← hfj, ← hfij, hx]; exact dvd_mul_right _ _
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow hdvd)
      exact hp3 this
  · exact fun h => ((hf j hj).2 (by omega)).1.2 i hi hij h

theorem OMA.A356867.inj (f : ℕ → ℕ) (hf : Rule f) :
    ∀ i j, 1 ≤ i → 1 ≤ j → f i = f j → i = j := by
  intro i j hi hj h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (OMA.A356867.ne_of_lt f hf i j hi hlt)
  · exact heq
  · exact absurd h.symm (OMA.A356867.ne_of_lt f hf j i hj hgt)

theorem OMA.A356867.f_one (f : ℕ → ℕ) (hf : Rule f) : f 1 = 1 :=
  (hf 1 le_rfl).1 (by simp)

theorem OMA.A356867.exhaust (f : ℕ → ℕ) (hf : Rule f) (k : ℕ) (hk : 1 ≤ k) (p : ℕ)
    (hp : p.Prime) (hp3 : p ≠ 3) : ∃ n, 1 ≤ n ∧ f n = p * f k := by
  by_contra hcon
  push_neg at hcon
  set t := p * f k with ht
  -- every `3 ^ m + k` with `k < 3 ^ m` takes a value `≤ t`
  have hle : ∀ m, k < 3 ^ m → f (3 ^ m + k) ≤ t := by
    intro m hm
    have hlog := OMA.A356867.log_eq hm
    have hn1 : 1 ≤ 3 ^ m + k := by omega
    have hsub : 3 ^ m + k - 3 ^ Nat.log 3 (3 ^ m + k) = k := by rw [hlog]; omega
    have hL := (hf (3 ^ m + k) hn1).2 (by rw [hsub]; omega)
    rw [hsub] at hL
    exact hL.2 ⟨⟨p, hp, hp3, rfl⟩, fun i hi _ => hcon i hi⟩
  have hkM : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range (t + 2)) (t := Finset.range (t + 1))
    (fun j => f (3 ^ (k + j) + k)) (by
      intro j _
      simp only [Finset.coe_range, Set.mem_Iio]
      have : k < 3 ^ (k + j) := lt_of_lt_of_le hkM (Nat.pow_le_pow_right (by norm_num) (by omega))
      have := hle (k + j) this
      omega) (by
      intro j1 _ j2 _ hj
      have h1 := OMA.A356867.inj f hf _ _ (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity)) hj
      have h2 : 3 ^ (k + j1) = 3 ^ (k + j2) := by omega
      have h3 : k + j1 = k + j2 := Nat.pow_right_injective (show 2 ≤ 3 by norm_num) h2
      omega)
  simp at hcard

theorem OMA.A356867.surj (f : ℕ → ℕ) (hf : Rule f) : ∀ x, 1 ≤ x → ∃ n, 1 ≤ n ∧ f n = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hpow : ∃ m, x = 3 ^ m
    · obtain ⟨m, rfl⟩ := hpow
      refine ⟨3 ^ m, Nat.succ_le_of_lt (by positivity), (hf _ (Nat.succ_le_of_lt (by positivity))).1 ?_⟩
      rw [Nat.log_pow (by norm_num)]; simp
    · have hp : ∃ p, p.Prime ∧ p ∣ x ∧ p ≠ 3 := by
        by_contra hno
        push_neg at hno
        exact hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
          (fun {d} hd hdx => hno d hd hdx)⟩
      obtain ⟨p, hp, hpx, hp3⟩ := hp
      obtain ⟨y, rfl⟩ := hpx
      have hp2 := hp.two_le
      have hy : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with h | h
        · subst h; simp at hx
        · exact h
      obtain ⟨k, hk, hfk⟩ := ih y (by nlinarith) hy
      obtain ⟨n, hn, hfn⟩ := OMA.A356867.exhaust f hf k hk p hp hp3
      exact ⟨n, hn, by rw [hfn, hfk]⟩

theorem OMA.A356867.prime_val (f : ℕ → ℕ) (hf : Rule f) (n : ℕ) (hn : 1 ≤ n)
    (hpr : (f n).Prime) (h3 : f n ≠ 3) : n - 3 ^ Nat.log 3 n = 1 := by
  by_cases hk : n - 3 ^ Nat.log 3 n = 0
  · exfalso
    have hfn := (hf n hn).1 hk
    have hn3 : n = 3 ^ Nat.log 3 n := by
      have := Nat.pow_log_le_self 3 (show n ≠ 0 by omega); omega
    rw [hfn] at hpr h3
    rcases Nat.eq_zero_or_pos (Nat.log 3 n) with h0 | h0
    · rw [hn3, h0] at hpr; exact Nat.not_prime_one hpr
    · have hdvd : 3 ∣ n := by
        rw [hn3]; exact dvd_pow_self 3 (by omega)
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).1 hdvd).symm
  · obtain ⟨⟨p, hp, -, hx⟩, -⟩ := ((hf n hn).2 (by omega)).1
    rw [hx] at hpr
    rcases Nat.prime_mul_iff.1 hpr with ⟨-, h1⟩ | ⟨-, h1⟩
    · have := OMA.A356867.inj f hf (n - 3 ^ Nat.log 3 n) 1 (by omega) le_rfl
        (by rw [h1, OMA.A356867.f_one f hf])
      exact this
    · exact absurd h1 hp.one_lt.ne'

theorem OMA.A356867.f_two (f : ℕ → ℕ) (hf : Rule f) : f 2 = 2 := by
  have hlog : Nat.log 3 2 = 0 := Nat.log_eq_zero_iff.2 (Or.inl (by norm_num))
  have hL := (hf 2 (by norm_num)).2 (by rw [hlog]; norm_num)
  rw [hlog, show 2 - 3 ^ 0 = 1 by norm_num, OMA.A356867.f_one f hf] at hL
  have hle : f 2 ≤ 2 := hL.2 ⟨⟨2, Nat.prime_two, by norm_num, by norm_num⟩, fun i hi hi2 => by
    have : i = 1 := by omega
    subst this; rw [OMA.A356867.f_one f hf]; norm_num⟩
  obtain ⟨⟨p, hp, -, hx⟩, -⟩ := hL.1
  have := hp.two_le
  omega

theorem OMA.A356867.f_three (f : ℕ → ℕ) (hf : Rule f) : f 3 = 3 := by
  have hlog : Nat.log 3 3 = 1 := by
    have := Nat.log_pow (b := 3) (by norm_num) 1; simpa using this
  exact (hf 3 (by norm_num)).1 (by rw [hlog]; norm_num)

theorem OMA.A356867.order (f : ℕ → ℕ) (hf : Rule f) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (f i).Prime → (f j).Prime → f i < f j → i < j := by
  intro i j hi hj hpi hpj hlt
  by_contra hji
  have hji' : j < i := by
    rcases Nat.lt_or_ge j i with h | h
    · exact h
    · exfalso; have : i = j := by omega
      subst this; omega
  have f1 := OMA.A356867.f_one f hf
  have f2 := OMA.A356867.f_two f hf
  have f3 := OMA.A356867.f_three f hf
  by_cases hi3 : f i = 3
  · have : i = 3 := OMA.A356867.inj f hf _ _ hi (by norm_num) (by rw [hi3, f3])
    subst this
    interval_cases j
    · rw [f1] at hpj; exact Nat.not_prime_one hpj
    · omega
  by_cases hj3 : f j = 3
  · have hfi2 : f i = 2 := by
      have := hpi.two_le; omega
    have : i = 2 := OMA.A356867.inj f hf _ _ hi (by norm_num) (by rw [hfi2, f2])
    subst this
    have : j = 1 := by omega
    subst this
    rw [f1] at hpj; exact Nat.not_prime_one hpj
  have hkj := OMA.A356867.prime_val f hf j hj hpj hj3
  have hL := (hf j hj).2 (by omega)
  rw [hkj, f1] at hL
  have := hL.2 ⟨⟨f i, hpi, hi3, by ring⟩, fun l hl hlj =>
    OMA.A356867.ne_of_lt f hf l i hl (by omega)⟩
  omega

/-! Existence: build the sequence by strong recursion. -/

noncomputable def OMA.A356867.step (n : ℕ) (prev : (m : ℕ) → m < n → ℕ) : ℕ :=
  if 0 < n - 3 ^ Nat.log 3 n then
    sInf {x | (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
      x = p * (if hm : n - 3 ^ Nat.log 3 n < n then prev _ hm else 0)) ∧
      ∀ i, 1 ≤ i → ∀ hi : i < n, prev i hi ≠ x}
  else n

noncomputable def OMA.A356867.g (n : ℕ) : ℕ := Nat.strongRec OMA.A356867.step n

theorem OMA.A356867.g_eq (n : ℕ) :
    OMA.A356867.g n = OMA.A356867.step n (fun m _ => OMA.A356867.g m) :=
  Nat.strongRec_eq _ _

theorem OMA.A356867.g_rule : ∀ n, 1 ≤ n → 1 ≤ OMA.A356867.g n ∧
    (n - 3 ^ Nat.log 3 n = 0 → OMA.A356867.g n = n) ∧
    (0 < n - 3 ^ Nat.log 3 n →
      IsLeast {x : ℕ | (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ x = p * OMA.A356867.g (n - 3 ^ Nat.log 3 n)) ∧
          ∀ i : ℕ, 1 ≤ i → i < n → OMA.A356867.g i ≠ x} (OMA.A356867.g n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hlt := OMA.A356867.sub_lt n hn
    by_cases hk : n - 3 ^ Nat.log 3 n = 0
    · have hg : OMA.A356867.g n = n := by
        rw [OMA.A356867.g_eq, OMA.A356867.step, if_neg (by omega)]
      exact ⟨by omega, fun _ => hg, fun h => by omega⟩
    · have hk1 : 1 ≤ n - 3 ^ Nat.log 3 n := by omega
      have hgk := (ih _ hlt hk1).1
      -- a candidate exists
      obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes
        ((Finset.range n).sum OMA.A356867.g + 4)
      have hex : ∃ x, (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
          x = p * OMA.A356867.g (n - 3 ^ Nat.log 3 n)) ∧
          ∀ i, 1 ≤ i → ∀ hi : i < n, OMA.A356867.g i ≠ x := by
        refine ⟨p * OMA.A356867.g (n - 3 ^ Nat.log 3 n), ⟨p, hp, by omega, rfl⟩, ?_⟩
        intro i _ hi
        have h1 : OMA.A356867.g i ≤ (Finset.range n).sum OMA.A356867.g :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
        have h2 : p ≤ p * OMA.A356867.g (n - 3 ^ Nat.log 3 n) := Nat.le_mul_of_pos_right _ hgk
        omega
      have hg : OMA.A356867.g n = sInf {x | (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
          x = p * OMA.A356867.g (n - 3 ^ Nat.log 3 n)) ∧
          ∀ i, 1 ≤ i → ∀ hi : i < n, OMA.A356867.g i ≠ x} := by
        rw [OMA.A356867.g_eq, OMA.A356867.step, if_pos (by omega)]
        simp only [dif_pos hlt]
      have hspec : (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
          OMA.A356867.g n = p * OMA.A356867.g (n - 3 ^ Nat.log 3 n)) ∧
          ∀ i, 1 ≤ i → ∀ hi : i < n, OMA.A356867.g i ≠ OMA.A356867.g n := by
        rw [hg]; exact Nat.sInf_mem hex
      refine ⟨?_, fun h => absurd h hk, fun _ => ⟨?_, ?_⟩⟩
      · obtain ⟨⟨q, hq, -, hx⟩, -⟩ := hspec
        rw [hx]; have := hq.two_le; nlinarith
      · exact ⟨hspec.1, fun i hi hin => hspec.2 i hi hin⟩
      · intro y hy
        rw [hg]
        exact Nat.sInf_le ⟨hy.1, fun i hi hin => hy.2 i hi hin⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a356867.main := by
  refine ⟨⟨OMA.A356867.g, fun n hn => (OMA.A356867.g_rule n hn).2⟩, fun f hf => ⟨⟨?_, ?_, ?_⟩,
    OMA.A356867.order f hf⟩⟩
  · intro n hn; exact OMA.A356867.pos f hf n hn
  · intro i hi j hj h; exact OMA.A356867.inj f hf i j hi hj h
  · intro x hx
    obtain ⟨n, hn, hfn⟩ := OMA.A356867.surj f hf x hx
    exact ⟨n, hn, hfn⟩
