import OMAReductions.R_oeis_a252668_R1

open OMA.S_oeis_a252668

private def periodMask (d : ℕ) := (2^(d*(65536/d+1))-1)/(2^d-1)
private def periods := (List.range 254).map (fun i => i+2)
private def checks (d : ℕ) := decide (0 < d ∧
  periodMask d % 2^d = 1 ∧
  (periodMask d >>> d) % 2^(65536-d) = periodMask d % 2^(65536-d))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem allPeriods : periods.all checks = true := by decide +kernel

private theorem marks (d : ℕ) (hd : d ∈ periods) (n : ℕ) (hn : n < 65536) :
    (periodMask d).testBit n = true ↔ d ∣ n := by
  obtain ⟨hp, hlow, hshift⟩ : 0 < d ∧ periodMask d % 2^d = 1 ∧
      (periodMask d >>> d) % 2^(65536-d) = periodMask d % 2^(65536-d) :=
    of_decide_eq_true (List.all_eq_true.mp allPeriods d hd)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : n < d
    · have h := congrArg (fun w : ℕ => w.testBit n) hlow
      simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and] at h
      rw [h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hv
        by_contra hn'
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hv
        omega
    · have hb : n-d < 65536-d := by omega
      have h := congrArg (fun w : ℕ => w.testBit (n-d)) hshift
      simp only [Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and, Nat.testBit_shiftRight,
        Nat.add_sub_of_le (show d ≤ n by omega)] at h
      rw [h, ih (n-d) (by omega) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]

private def unionMask : List ℕ → ℕ
  | [] => 0
  | d :: ds => periodMask d ||| unionMask ds

private theorem union_spec (ds : List ℕ) (n : ℕ) :
    (unionMask ds).testBit n = true ↔ ∃ d ∈ ds, (periodMask d).testBit n = true := by
  induction ds with
  | nil => simp [unionMask]
  | cons d ds ih => simp [unionMask, ih]

private def compositeComplement : ℕ := (2^65536-1) ^^^ (unionMask periods % 2^65536)

private def smallPrimeBits : ℕ := 3622934801701902697686555901643181168549895964810913375391936802953324275884

private def bits : ℕ := ((compositeComplement >>> 256) <<< 256) + smallPrimeBits

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem sieve_eq : bits >>> 256 =
    (((2^65536-1) ^^^ (unionMask periods % 2^65536)) >>> 256) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem bit_prime (n : ℕ) (hb : n < 65536) : bits.testBit n = true ↔ n.Prime := by
  by_cases h : n < 256
  · have ht : ∀ i : Fin 256, bits.testBit i.val = true ↔ i.val.Prime := by decide +kernel
    exact ht ⟨n,h⟩
  have he := congrArg (fun w : ℕ => w.testBit (n-256)) sieve_eq
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le (show 256 ≤ n by omega),
    Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hb, decide_true,
    Bool.true_and, Bool.true_xor] at he
  rw [he, Bool.not_eq_true']
  have hperiod (d : ℕ) : d ∈ periods ↔ 2 ≤ d ∧ d ≤ 255 := by
    simp only [periods, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      omega
    · rintro ⟨hx,hy⟩
      exact ⟨d-2, by omega, by omega⟩
  constructor
  · intro hv
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hle hdiv
    have hroot : n.sqrt < 256 := Nat.sqrt_lt.mpr (by omega)
    have hm := (hperiod d).mpr ⟨hd,by omega⟩
    have ht := (union_spec periods n).mpr ⟨d,hm,(marks d hm n hb).mpr hdiv⟩
    simp_all
  · intro hp
    cases hv : (unionMask periods).testBit n with
    | false => rfl
    | true =>
      obtain ⟨d,hd,hh⟩ := (union_spec periods n).mp hv
      have hl := (hperiod d).mp hd
      have h1 := Nat.prime_def_lt.mp hp |>.2 d (by omega) ((marks d hd n hb).mp hh)
      omega

-- Consecutive prime gaps certify the zero-indexed lookup table.
-- The primes below 8192 in order, read off `bits` (the earlier proof of this step listed them).
private def plist : List ℕ := (List.range 8192).filter bits.testBit

private def value (i : ℕ) := plist.getD i 0

private def checkGap (i : ℕ) : Bool :=
  let q := value i
  let r := value (i+1)
  decide (q < r ∧ r ≤ 65536 ∧ (bits >>> q) % 2^(r-q) = 1)

private theorem gap_primes {q r : ℕ} (hqr : q < r) (hb : r ≤ 65536)
    (hword : (bits >>> q) % 2^(r-q) = 1) (t : ℕ) (ht : t < r-q) :
    (q+t).Prime ↔ t = 0 := by
  have he := congrArg (fun w : ℕ => w.testBit t) hword
  simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and, Nat.testBit_shiftRight] at he
  rw [← bit_prime (q+t) (by omega), he, Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem gap_count {q r : ℕ} (hqr : q < r) (hb : r ≤ 65536)
    (hw : (bits >>> q) % 2^(r-q) = 1) : Nat.count (fun d => (q+d).Prime) (r-q) = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have he : ((Finset.range (r-q)).filter fun k => (q+k).Prime) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk,hp⟩
      exact (gap_primes hqr hb hw k hk).mp hp
    · rintro rfl
      exact ⟨by omega, (gap_primes hqr hb hw 0 (by omega)).mpr rfl⟩
  rw [he, Finset.card_singleton]

private def gapBlock (j : ℕ) := (List.range 50).all (fun i => checkGap (50*j+i))

private theorem gap_0 : gapBlock 0 = true := by decide +kernel
private theorem gap_1 : gapBlock 1 = true := by decide +kernel
private theorem gap_2 : gapBlock 2 = true := by decide +kernel
private theorem gap_3 : gapBlock 3 = true := by decide +kernel
private theorem gap_4 : gapBlock 4 = true := by decide +kernel
private theorem gap_5 : gapBlock 5 = true := by decide +kernel
private theorem gap_6 : gapBlock 6 = true := by decide +kernel
private theorem gap_7 : gapBlock 7 = true := by decide +kernel
private theorem gap_8 : gapBlock 8 = true := by decide +kernel
private theorem gap_9 : gapBlock 9 = true := by decide +kernel
private theorem gap_10 : gapBlock 10 = true := by decide +kernel
private theorem gap_11 : gapBlock 11 = true := by decide +kernel
private theorem gap_12 : gapBlock 12 = true := by decide +kernel
private theorem gap_13 : gapBlock 13 = true := by decide +kernel
private theorem gap_14 : gapBlock 14 = true := by decide +kernel
private theorem gap_15 : gapBlock 15 = true := by decide +kernel
private theorem gap_16 : gapBlock 16 = true := by decide +kernel
private theorem gap_17 : gapBlock 17 = true := by decide +kernel

private theorem gapBlocks (j : Fin 18) : gapBlock j.val = true := by
  fin_cases j
  · exact gap_0
  · exact gap_1
  · exact gap_2
  · exact gap_3
  · exact gap_4
  · exact gap_5
  · exact gap_6
  · exact gap_7
  · exact gap_8
  · exact gap_9
  · exact gap_10
  · exact gap_11
  · exact gap_12
  · exact gap_13
  · exact gap_14
  · exact gap_15
  · exact gap_16
  · exact gap_17

private theorem gapAt (i : ℕ) (hi : i < 900) : checkGap i = true := by
  have h := List.all_eq_true.mp (gapBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkGap (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h

private theorem indexedCount (i : ℕ) (hi : i ≤ 900) : Nat.count Nat.Prime (value i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have h := gapAt i (by omega)
    simp only [checkGap, decide_eq_true_eq] at h
    obtain ⟨hl,hb,hw⟩ := h
    have h := Nat.count_add (p := Nat.Prime) (value i) (value (i+1)-value i)
    rwa [Nat.add_sub_of_le hl.le, gap_count hl hb hw, ih (by omega)] at h

private theorem indexed (k : ℕ) (hk : 0 < k) (hb : k ≤ 900) : pr k = value (k-1) := by
  let i := k-1
  have h := gapAt i (by dsimp [i]; omega)
  simp only [checkGap, decide_eq_true_eq] at h
  obtain ⟨hl,ht,hw⟩ := h
  have hp : (value i).Prime := by simpa using (gap_primes hl ht hw 0 (by omega)).mpr rfl
  unfold pr
  exact (congrArg (Nat.nth Nat.Prime) (indexedCount (k-1) (by omega)).symm).trans (Nat.nth_count hp)


private def ds (x : ℕ) := (Nat.digits 10 x).sum

private theorem peel (x : ℕ) : ds x = x%10 + ds (x/10) := by
  by_cases h : x = 0
  · subst x
    decide +kernel
  · simp only [ds, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private theorem splitSum (k x : ℕ) : ds x = ds (x%10^k) + ds (x/10^k) := by
  induction k generalizing x with
  | zero => simp [ds,Nat.mod_one]
  | succ k ih =>
    rw [pow_succ', peel x, peel (x % (10*10^k)), Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, ih (x/10), Nat.add_assoc]

private def four (x : ℕ) := x%10 + (x/10%10 + (x/100%10 + x/1000))

private theorem fourOK (x : ℕ) (hx : x < 10000) : four x = ds x := by
  have h0 : x/10/10/10/10 = 0 := by omega
  calc
    four x = x%10 + (x/10%10 + (x/10/10%10 + (x/10/10/10%10 + ds 0))) := by
      have hz : ds 0 = 0 := rfl
      rw [hz]
      unfold four
      omega
    _ = ds x := by
      rw [← h0,← peel,← peel,← peel,← peel]

private def width (j : ℕ) := 4*2^j
private def digitTotal : ℕ → ℕ → ℕ
  | 0, x => four x
  | j+1, x => if x < 10000 then four x else
      let w := 10^(width j)
      digitTotal j (x%w) + digitTotal j (x/w)

private theorem totalOK (j x : ℕ) (hx : x < 10^(width j)) : digitTotal j x = ds x := by
  induction j generalizing x with
  | zero => exact fourOK x hx
  | succ j ih =>
    rw [digitTotal]
    split
    · exact fourOK _ (by assumption)
    · have hw : 0 < 10^(width j) := by positivity
      have hdup : width (j+1) = width j + width j := by simp [width,pow_succ]; omega
      rw [hdup,pow_add] at hx
      dsimp only
      rw [ih _ (Nat.mod_lt _ hw),ih _ ((Nat.div_lt_iff_lt_mul hw).mpr hx),← splitSum]
private def witnessWord (j : ℕ) : ℕ :=
  (if j < 14 then (if j < 7 then (if j < 3 then (if j < 1 then 5144709861503713412763191872503605907391297278637851012935479044416094654279037908002273922870315816997664368735736851981692326350626681257984 else (if j < 2 then 44109461062713131974236740303773216496306993550179146229184545085240369453433161299995892340299380177488584342192898352892295780470380146491586 else 31726568490727968994827931461238597384903566247736331118846079359134459076258067892118995751399926612692622439024137047978266546945782615933019)) else (if j < 5 then (if j < 4 then 83465815547777456518589269086483762176759519476593408609919276856732385390791219258186834127311118730102385918817923282070286008780129917894809 else 228935640691184409515037662368205469491461656432033273538769731576238365278459793245781250544548162389578253834617244276725208060322137366496821) else (if j < 6 then 65641979828794649939998516691248726742665152103787208577103855152520257659063198821288840334397660349397564366000813741330295755260939210949208 else 85171060757779244017439161137394616416938141595399058568049423420301893647503056812067928561753510243581459028762634434544569729784756630193613))) else (if j < 10 then (if j < 8 then 96412825172349117888014667515239013939005843115732983081384032559240345616907606733426561573596086687674170625295317912011571837465836443926996 else (if j < 9 then 57735887691096276547902123077816313423007875574127555284699693328885943156151911047741371064249998091689570228471728837873081900321067794172452 else 63088624690943036083857324930105233747402526879068134106728028898433490864698482949808614122000360924556658174202997085172698726207143171097213)) else (if j < 12 then (if j < 11 then 145485446346094616954361719747565652378984895580266931122150766621273570334648240610270161703416124277190663135241254941996968815676027244446357 else 315340222271381948862033431590698588125885583536559484538594382423585776793159761485796000124186476765061880236747575615801382261162624813794803) else (if j < 13 then 83267086254974844303345134678897287678698821691355451144093977869793218124644241840178485848467414322475646852685641213011381919441005062262960 else 780927963482121385368260030606998153307009966945064800114730631386121914483274634443393326512435066495896250591084634904288350338346258511412218)))) else (if j < 21 then (if j < 17 then (if j < 15 then 206357128286448846323335769662643370730102501046618713291916175104689590316064225986232622521910791918700892279719904778882060537145942661667781 else (if j < 16 then 112705659781661918974145450673145054271921910605991482191216645920332065274209100447622206734900208509802974810570560143546525922195074560528611 else 120422724924127419118559622922824735491046010602295619060881310226871424687339958285746299336130946629339705740874787983754205593856785773988164)) else (if j < 19 then (if j < 18 then 513884563740606761453503929063320535066968451731332307117081160476830585541999047598071040579135426669516341830696025480530541581909296873507290 else 138060105905252223986889777470603364459671957135052785947643341680056393494471399825027421782480054009517593799313881404976527954088374934635831) else (if j < 20 then 146054994805478211485423651825037014347455630842083145526152232039606990326922693805067049687898113086796588133257079745926712591852321922651657 else 1061197153179666015590037341480465526903427427031715642722551994369217028986094702895713070098786261491192508288923000917721181275165839196292593))) else (if j < 25 then (if j < 23 then (if j < 22 then 319343928928119670737770117434908357680106777546765939136905221205024093481436659094766931168085523547395720019295401086409311393528284391081552 else 168882205123806108237924368568643806030951100394350239321730721650180462736015796975101757196312347649696445575076097275236664359169895791167159) else (if j < 24 then 354234060207171373307185065916402318353425872732325535533832557852144695190023110857796938646213361305605523048567763554569324760955655055547277 else 924886339406915984337160440736614392806412289886591514990477102242938064741508813616817183272082793232254617612662998132017248875723033780031066)) else (if j < 27 then (if j < 26 then 389235676585251316507984713005119486446484644808854237272110885838392841299768437181745465506078525446174857367335837624006077945683606226723658 else 812459390792266357136809784161035734802869477314367937657045345199425553810814403338200700102700724709002511747711414919432324609733574375022524) else (if j < 28 then 843530530240363401729181911096600041373716026261966287655142560954990059637184099643422274874297156494975823099459868073183365124847230030188804 else 2543423028515628945734)))))

private def witness (i : ℕ) := (witnessWord (i/32) >>> (15*(i%32))) % 32768


private def good (i : ℕ) :=
  let n := i+1
  let x := 5^(witness n)
  let v := digitTotal 13 x
  decide (n < 3 ∨ (x < 10^(width 13) ∧ value i ∣ v/2^(padicValNat 2 v)))

private def passedBlock (j : ℕ) := (List.range 50).all (fun i => good (50*j+i))

private theorem passed_0 : passedBlock 0 = true := by decide +kernel
private theorem passed_1 : passedBlock 1 = true := by decide +kernel
private theorem passed_2 : passedBlock 2 = true := by decide +kernel
private theorem passed_3 : passedBlock 3 = true := by decide +kernel
private theorem passed_4 : passedBlock 4 = true := by decide +kernel
private theorem passed_5 : passedBlock 5 = true := by decide +kernel
private theorem passed_6 : passedBlock 6 = true := by decide +kernel
private theorem passed_7 : passedBlock 7 = true := by decide +kernel
private theorem passed_8 : passedBlock 8 = true := by decide +kernel
private theorem passed_9 : passedBlock 9 = true := by decide +kernel
private theorem passed_10 : passedBlock 10 = true := by decide +kernel
private theorem passed_11 : passedBlock 11 = true := by decide +kernel
private theorem passed_12 : passedBlock 12 = true := by decide +kernel
private theorem passed_13 : passedBlock 13 = true := by decide +kernel
private theorem passed_14 : passedBlock 14 = true := by decide +kernel
private theorem passed_15 : passedBlock 15 = true := by decide +kernel
private theorem passed_16 : passedBlock 16 = true := by decide +kernel
private theorem passed_17 : passedBlock 17 = true := by decide +kernel

private theorem passedBlocks (j : Fin 18) : passedBlock j.val = true := by
  fin_cases j
  · exact passed_0
  · exact passed_1
  · exact passed_2
  · exact passed_3
  · exact passed_4
  · exact passed_5
  · exact passed_6
  · exact passed_7
  · exact passed_8
  · exact passed_9
  · exact passed_10
  · exact passed_11
  · exact passed_12
  · exact passed_13
  · exact passed_14
  · exact passed_15
  · exact passed_16
  · exact passed_17

private theorem passedAt (i : ℕ) (hi : i < 900) : good i = true := by
  have h := List.all_eq_true.mp (passedBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change good (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h


theorem OMA.solution : OMA.R_oeis_a252668_R1.H1 := by
  intro n hn hb
  refine ⟨witness n,?_⟩
  have hi : n-1 < 900 := by omega
  have h := passedAt (n-1) hi
  have hd : n-1+1=n := by omega
  simp only [good,hd,decide_eq_true_eq] at h
  obtain ⟨hlt,hdiv⟩ := h.resolve_left (by omega)
  rw [totalOK _ _ hlt] at hdiv
  unfold s
  rw [indexed n (by omega) hb]
  exact hdiv

