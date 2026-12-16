import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck027OKc3888 : Span terminate 3888 3912:=spanProof terminate 3888 24 (by decide +kernel)
theorem OysterDeck027OKc3912 : Span terminate 3912 3936:=spanProof terminate 3912 24 (by decide +kernel)
theorem OysterDeck027OKc3936 : Span terminate 3936 3960:=spanProof terminate 3936 24 (by decide +kernel)
theorem OysterDeck027OKc3960 : Span terminate 3960 3984:=spanProof terminate 3960 24 (by decide +kernel)
theorem OysterDeck027OKc3984 : Span terminate 3984 4008:=spanProof terminate 3984 24 (by decide +kernel)
theorem OysterDeck027OKc4008 : Span terminate 4008 4032:=spanProof terminate 4008 24 (by decide +kernel)
theorem OysterDeck027OK : Span terminate 3888 4032:=(spanJoin (spanJoin OysterDeck027OKc3888 (spanJoin OysterDeck027OKc3912 OysterDeck027OKc3936)) (spanJoin OysterDeck027OKc3960 (spanJoin OysterDeck027OKc3984 OysterDeck027OKc4008)))
end K3.Oyster
